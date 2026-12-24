# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""gdb pretty printers for libq: a num, a quantity or a point as its value.

    (gdb) source /path/to/libq/tools/gdb/libq_printers.py
    (gdb) print total
    $1 = 48.68 USD
    (gdb) print room
    $2 = 20.0 deg_C @ice_point

(In ~/.gdbinit the first line loads them in every session. `print /r x` shows the members.)

The number has the digits q::to_string gives it, the unit its spelling in the type. Both come from the type's name
alone, q::id<q::key{"[0..1000000] 1/100 [USD] round_half_away"}>: its text is the grid (include/q/id/detail/
id_text.hpp), which says what the raw means. A raw that is no value of the grid (a variable not yet initialized) is
shown as such.

std::vector, std::optional, std::expected and std::variant of them have printers here too: libstdc++'s stop with
"syntax error" (or find a variant empty), since gdb cannot parse a type name that holds a string.

In a backtrace a function's name holds its types as q::id<"[0..100] 1/4">, not letter by letter.
"""

import re
from fractions import Fraction
from math import gcd

import gdb
import gdb.printing
from gdb.FrameDecorator import FrameDecorator

ID = re.compile(r'^q::id<q::key\{"(.*)"\}>$', re.S)


def number(text):
    """A number of a key's text: an integer (decimal, 0x…, 0x…p…) or N/D."""

    def integer(t):
        mantissa, _, exponent = t.partition("p")
        return Fraction(int(mantissa, 0)) * Fraction(2) ** int(exponent or 0)

    num, _, den = text.partition("/")
    return integer(num) / integer(den or "1")


def gcd_of(a, b):
    """The largest rational that a and b are whole multiples of."""
    return Fraction(gcd(a.numerator * b.denominator, b.numerator * a.denominator), a.denominator * b.denominator)


def storage_bytes(value):
    """The size of the unsigned integer that holds value."""
    return next(size for size in (1, 2, 4, 8, 16) if value < 1 << 8 * size)


def digits(value):
    """An integer's digits: decimal, hexadecimal past Python's limit for a conversion."""
    try:
        return str(value)
    except ValueError:
        return hex(value)


class Grid:
    """The grid and the unit of a key's canonical text."""

    def __init__(self, text):
        self.interval = text[: re.search(r"[\])]", text).end()]
        limits = self.interval[1:-1].split("..")
        self.lower, self.upper = number(limits[0]), number(limits[-1])
        rest = text[len(self.interval) :].lstrip()
        self.notch = None
        if rest.startswith("<"):  # a continuous grid, its values exact fractions
            self.notch = Fraction(0)
            rest = rest[rest.index(">") + 1 :]
        elif step := re.match(r"[0-9][0-9a-fxp/+-]*", rest):
            self.notch = number(step[0])
            rest = rest[step.end() :]
        if self.notch is None:  # the one the limits derive
            self.notch = gcd_of(gcd_of(Fraction(1), self.lower), self.upper)
        if self.interval[0] == "(":
            self.lower += self.notch
        if self.interval[-1] == ")":
            self.upper -= self.notch
        self.unit = self.read_unit(rest.lstrip())

    @staticmethod
    def read_unit(rest):
        """"deg_C @ice_point" of "[deg_C]{…} @ice_point clamp", "" of a number."""
        if not rest.startswith("["):
            return ""
        depth = 0
        for end, c in enumerate(rest):
            depth += (c == "[") - (c == "]")
            if depth == 0:
                break
        unit = rest[1:end]
        origin = re.match(r"(?:\{[^}]*\})?( @\S+)", rest[end + 1 :])
        return ("" if unit == "1" else unit) + (origin[1] if origin else "")

    @property
    def counts_from_zero(self):
        """Whether an integer raw is value/notch, not the step from Lower (raw_counts_from_zero, id/grid.hpp)."""
        if self.lower == self.upper:
            return False
        lo, hi = self.lower / self.notch, self.upper / self.notch  # as multiples of the notch
        if lo == 0:
            return self.notch == 1
        if lo.denominator != 1 or lo < -(2**63) or hi >= 2**63 or hi - lo >= 2**64:
            return False
        if self.notch == 1 and lo < 0:
            return True
        if lo > 0:
            return self.notch == 1 and storage_bytes(hi) <= storage_bytes(hi - lo)
        signed = storage_bytes(2 * max(-lo - 1, hi, 0) + 1)  # a sign bit above the magnitude
        return signed <= storage_bytes(hi - lo)

    def contains(self, value):
        return self.lower <= value <= self.upper

    def text(self, value):
        """value as q::to_string writes it: the notch's decimals, else its shortest exact form."""
        decimals = 0
        if self.notch != 0 and self.lower != self.upper:  # a decimal notch fixes the digits
            unit = gcd_of(self.notch, self.lower).denominator
            if unit % 5 == 0:
                decimals = self.decimals(unit) or 0
        places = self.decimals(value.denominator)
        if places is None:
            return digits(value.numerator) + "/" + digits(value.denominator)
        decimals = max(decimals, places)
        whole, part = divmod(abs(value.numerator) * 10**decimals // value.denominator, 10**decimals)
        return ("-" if value < 0 else "") + digits(whole) + ("." + str(part).zfill(decimals) if decimals else "")

    @staticmethod
    def decimals(denominator):
        """The decimals of 1/denominator, None where they do not end."""
        twos = fives = 0
        while denominator % 2 == 0:
            denominator, twos = denominator // 2, twos + 1
        while denominator % 5 == 0:
            denominator, fives = denominator // 5, fives + 1
        return max(twos, fives) if denominator == 1 else None


def field_names(value):
    return {f.name for f in value.type.strip_typedefs().fields()}


def raw_of(value):
    """The raw of a num, or of the number inside a quantity or a point."""
    while True:
        value = value[value.type.strip_typedefs().fields()[0]]  # the base that holds the member
        if "Raw" in field_names(value):
            return value["Raw"]
        value = value["Value"]


def integer_of(raw):
    """A builtin integer, or a wide_int from its limbs."""
    if raw.type.strip_typedefs().code != gdb.TYPE_CODE_STRUCT:
        return int(raw)
    words = raw["Word"]
    first, last = words.type.range()
    bits = 8 * words[0].type.sizeof
    value = sum(int(words[i]) << bits * i for i in range(first, last + 1))
    signed = re.search(r"wide_int<[^,]*, *true", raw.type.strip_typedefs().name)
    return value - (1 << bits * (last + 1)) if signed and value >> bits * (last + 1) - 1 else value


class IdPrinter:
    """A num, a quantity or a point."""

    def __init__(self, value):
        self.value = value

    def to_string(self):
        grid = Grid(ID.match(type_name(self.value))[1])
        shown = self.number(grid)
        return shown + " " + grid.unit if grid.unit else shown

    def number(self, grid):
        if grid.lower == grid.upper:  # a point: the type holds its value
            return grid.text(grid.lower)
        raw = raw_of(self.value)
        if grid.notch == 0:
            num, den = integer_of(raw["Num"]), integer_of(raw["Den"])  # (the 64-bit fraction's sign is Den's)
            value = Fraction(num, den) if den else None
            shown = f"{num}/{den}"
        else:
            shown = integer_of(raw)
            value = shown * grid.notch if grid.counts_from_zero else grid.lower + shown * grid.notch
        if value is None or not grid.contains(value):
            return f"<no value of {grid.interval}: raw {shown}>"
        return grid.text(value)


class VectorPrinter:
    """std::vector of them."""

    def __init__(self, value):
        data = value["_M_impl"]
        self.start, self.finish, self.end = (data["_M_" + n] for n in ("start", "finish", "end_of_storage"))

    def to_string(self):
        return f"std::vector of length {self.finish - self.start}, capacity {self.end - self.start}"

    def children(self):
        for i in range(int(self.finish - self.start)):
            yield f"[{i}]", (self.start + i).dereference()

    def display_hint(self):
        return "array"


class OptionalPrinter:
    """std::optional of one."""

    def __init__(self, value):
        payload = value["_M_payload"]
        self.engaged, self.held = bool(payload["_M_engaged"]), payload["_M_payload"]["_M_value"]

    def to_string(self):
        return "std::optional" if self.engaged else "std::optional [no contained value]"

    def children(self):
        if self.engaged:
            yield "[contained value]", self.held


class ExpectedPrinter:
    """std::expected of one."""

    def __init__(self, value):
        self.name, self.held = (
            ("[contained value]", value["_M_val"]) if value["_M_has_value"] else ("[error]", value["_M_unex"])
        )

    def to_string(self):
        return "std::expected"

    def children(self):
        yield self.name, self.held


class VariantPrinter:
    """std::variant with one among its alternatives."""

    def __init__(self, value):
        self.index, held = int(value["_M_index"]), value["_M_u"]
        self.held = None
        if self.index != (1 << 8 * value["_M_index"].type.sizeof) - 1:  # (an empty variant's)
            for _ in range(self.index):
                held = held["_M_rest"]
            self.held = held["_M_first"]["_M_storage"]

    def to_string(self):
        return "std::variant" if self.held is not None else "std::variant [no contained value]"

    def children(self):
        if self.held is not None:
            yield f"[index {self.index}]", self.held


class Names(FrameDecorator):
    """A frame whose function's name holds the text of a key, which gdb writes letter by letter."""

    LETTERS = re.compile(r"q::key\{char ?\[\d+\]\{((?:\(char\)\d+(?:, )?)+)\}\}")

    def function(self):
        name = super().function()
        if not isinstance(name, str):
            return name
        return self.LETTERS.sub(lambda m: '"' + "".join(chr(int(c)) for c in re.findall(r"\)(\d+)", m[1])) + '"', name)


class FrameFilter:
    name, enabled, priority = "libq", True, 100

    def filter(self, frames):
        return map(Names, frames)


def type_name(value):
    return value.type.unqualified().strip_typedefs().name or ""


def lookup(value):
    if value.type.code in (gdb.TYPE_CODE_REF, gdb.TYPE_CODE_RVALUE_REF):
        value = value.referenced_value()
    name = type_name(value)
    if ID.match(name):
        return IdPrinter(value)
    for prefix, printer in (
        ("std::vector<q::id<", VectorPrinter),
        ("std::optional<q::id<", OptionalPrinter),
        ("std::expected<q::id<", ExpectedPrinter),
    ):
        if name.startswith(prefix):
            return printer(value)
    if name.startswith("std::variant<") and "q::id<" in name:
        return VariantPrinter(value)
    return None


lookup.name, lookup.enabled = "libq", True  # (for `info pretty-printer` and `disable pretty-printer`)


def register(objfile):
    gdb.printing.register_pretty_printer(objfile, lookup, replace=True)


# For each object file, not for gdb as a whole: gdb asks the printers of the program's files first, libstdc++'s among
# them, in the order of the files, and the program itself is the first.
for loaded in gdb.objfiles():
    register(loaded)
gdb.events.new_objfile.connect(lambda event: register(event.new_objfile))
gdb.frame_filters[FrameFilter.name] = FrameFilter()
