# Freestanding and bare metal

The library never throws at run time, needs no FPU, and keeps text out of the
core. This page shows how to build without exceptions or floating point, and
where the limits are.

> [!IMPORTANT]
> `-ffreestanding` does not compile today. The library needs static reflection,
> and libstdc++ 16 has `<meta>` only as a hosted header. Everything below works
> with a hosted library, which is what the tests check.

**In short:**

- compile with `-fno-exceptions`;
- install an error handler, if aborting is not what a broken precondition should do;
- leave out the headers in this table;
- define `LIBQ_MATH_NO_FP` for the math without an FPU.

| Header | Brings |
|---|---|
| `id/io.hpp`, `units/io.hpp` | `<string>`, `<ostream>`, `<format>` |
| `id/random.hpp`, `units/random.hpp` | `<random>`, and with it `<cmath>` |
| `id/mdspan.hpp`, `units/mdspan.hpp` | `<mdspan>` |

## Errors without exceptions

A store that can fail reports through a value: a `std::expected` from `try_make`,
an `error&`, or a result that says it can fail
([Policies](../guide/policies.md#which-channel-reports-a-failure)). Test
`has_value()` and read `error()`; `.value()` would throw.

What is left is a broken precondition, such as a cursor stepped past its end. It
goes to one handler, which by default prints and aborts. Install your own at
start-up:

```cpp
#include <q/id.hpp>

#include <utility>

// Must not return: log, reset, longjmp.
[[noreturn]] void on_libq_error(q::error code, const char* what) noexcept {
    board_log(std::to_underlying(code), what);   // `what` is a static message
    board_fault_reset();
    for (;;) {}
}

int main() {
    q::set_error_handler(&on_libq_error);   // returns the previous handler
}
```

## Math without an FPU

Under `LIBQ_MATH_NO_FP` the math engine's floating-point paths and their
`#include <cmath>` are compiled out, and the integer path computes every result.
The functions, the types **and the values** are the same
([the math engine](math-engine.md#what-is-guaranteed)); only the speed differs.
Units and their math work too.

```bash
g++-16 -std=c++26 -freflection -DLIBQ_MATH_NO_FP -I include my_app.cpp
```

With CMake, set the option `LIBQ_MATH_NO_FP=ON`.

## Limits

- `-ffreestanding` waits for a libstdc++ whose `<meta>` is freestanding. The macro
  above and a trapping default handler are already in place for it.
- A bare-metal link needs `abort` for the default handler, and libm's `sqrt` and
  `fma` unless `LIBQ_MATH_NO_FP` is on.

`tests/freestanding_smoke.test.cpp` is a complete program with exceptions off and a
handler of its own.
