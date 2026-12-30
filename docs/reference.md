# Reference

Every public name, one line each, by header. The link in a section's title leads to the page that explains it.
A test (`tests/reference.test.cpp`) lists the library's names by reflection and fails when one is missing here.

- `T` is a num, quantity or point type, `Out` a type that you choose for the result, `F` a policy flag.
- **e** marks a result that is a `std::expected<…, error>` where the operation can fail for some value of its types.
- Names are in namespace `q` unless the section says otherwise. `q::detail` is not public.

## Types: `<q/id.hpp>`

[Grids](guide/grids.md), [types as text](guide/id.md), [policies](guide/policies.md)

| Name | Is |
|---|---|
| `id<"[0..10] 1/4 clamp">` | a number, quantity or point type, from its text or a `key` |
| `key{grid, policy}` | the same as a value, for types computed from values: `id<key{grid{0, N}, clamp}>` |
| `grid{{lower, upper}, notch}` | the values: Lower, Lower + Notch, …, Upper |
| `interval` | a grid's two limits |
| `bounds::half_open` | which limits of a grid are values |
| `per<N>` | the notch 1/N |
| `max_denominator{n}` | a continuous grid: every fraction with a denominator up to n |
| `grid_number` | the exact number that limits and notches are made of, at compile time only |
| `1.25_q`, `"1/3"_q`, `"42 [1..100)"_q` | constants: a number with the grid of its own value, or of the text |
| `quantity_like`, `point_like`, `num_like` | concepts: a quantity, a point, a num |

### Asking a type

| Name | Gives |
|---|---|
| `grid_of<T>` | the grid |
| `lower_of<T>`, `upper_of<T>`, `notch_of<T>` | its numbers; of a quantity with the unit |
| `interval_of<T>` | the interval |
| `policy_of<T>` | the policy |
| `step_count_of<T>` | the number of notches from Lower to Upper |
| `step_t<T>` | the type of `x.step()` |
| `hull(a, b)` | the smallest grid that holds every value of two grids |
| `includes(a, b)`, `excludes(a, b)`, `overlaps(a, b)` | whether interval a holds all of b, none of it, some of it |
| `num_assignable<L, R, F>` | concept: `L = R` compiles under the flags F |
| `explain_assignable<L, R, F>` | the same for a `static_assert`, which then prints each reason |

### Members of a number

A quantity has them too, but for `raw`, `from_raw` and the conversions.

| Name | Does |
|---|---|
| `T{v}`, `T{v, clamp}` | construct: proven by the grids, or with a flag that says what happens |
| `T::try_make(v)`, `T::try_make(v, F)` | **e** a store that reports |
| `x.with(F) = v` | one store under other flags; also `+=`, `-=`, `*=`, `/=`, `%=` |
| `x.on_error(ec) = v`, `x.on_error(set) = v`, `x.on_error(f) = v` | a store that reports into an `error`, an `error_set` or a function |
| `x.on_clamp(f) = v`, `x.on_wrap(f) = v` | a store that calls f with the overshoot, or with the number of periods |
| `x.to<U>()`, `x.to<U>(F)` | **e** a native number; plain where every value fits |
| `x.step()`, `T::from_step(i)` | the count of notches above Lower, and back (**e** where i may lie past the end) |
| `x.raw()`, `T::from_raw(r, unsafe)` | the stored integer, and back; that r is a step of T is your precondition |
| `x.numerator()`, `x.denominator()` | the exact value in lowest terms |
| `static_cast<int>(x)` | a builtin integer that holds every value converts |

### Policy flags

| Name | A store |
|---|---|
| `checked` | takes only what fits (the default) |
| `clamp` | takes the nearer limit |
| `wrap` | folds the value back |
| `unsafe` | trusts you that the value fits |
| `round_half_away`, `round_half_even` | rounds to the nearest, a tie away from 0 or to the even step |
| `round_floor`, `round_ceil`, `round_toward_zero` | rounds down, up, toward 0 |
| `policy_flag`, `has_flag(p, F)` | the type of a policy in a `key`, and whether it has a flag |
| `make_policy<F>()`, `make_policy<F>(ec)` | flags held in a template parameter, as an argument |

### Errors

[Hooks and errors](advanced/hooks-and-errors.md)

| Name | Is |
|---|---|
| `error` | the code of a failure |
| `error_set` | the codes of a run of operations, each once: `set.contains(e)`, `set.empty()`, `set.insert(e)` |
| `error_message(e)` | its text |
| `set_error_handler(h)`, `get_error_handler()`, `error_handler_t` | what a broken precondition calls |

## Arithmetic and casts: `<q/id.hpp>`

[Arithmetic](guide/arithmetic.md), [conversions](guide/conversions.md). All of these take quantities too, and
convert units exactly.

| Name | Gives |
|---|---|
| `a + b`, `a - b`, `a * b`, `-a` | the exact result, on a grid that holds all of them |
| `a / b`, `a % b` | **e** where b's grid holds 0: the exact quotient, the remainder |
| `mul<Out>(a, b)`, `mul<Out>(a, b, F)` | **e** the product, rounded once into Out |
| `div<Out>(a, b)`, `div<Out>(a, b, F)`, `div(a, b, F)` | **e** the quotient, rounded once into Out, or to an integer |
| `mod(a, b)`, `mod(a, b, F)` | **e** the remainder of a rounded quotient |
| `divmod(a, b)`, `divmod(a, b, F)`, `divmod_result` | **e** both, as `{Quotient, Remainder}` |
| `sum<Out>(range)`, `sum<Out>(range, F)` | **e** the exact total, checked once |
| `min(a, b)`, `max(a, b)`, `midpoint(a, b)` | on a grid that holds the result |
| `lerp(a, b, t)` | a + (b − a)·t; between a and b for t in [0, 1] |
| `abs(x)`, `floor(x)`, `ceil(x)`, `round(x)`, `trunc(x)`, `sqrt(x)` | deleted, with a message: they are in `q::math` |
| `to<T>(x)` | `x.to<T>()`, also of builtin numbers |
| `exact_cast<T>(x)` | **e** x as a T, if it is one exactly |
| `conversion_overflows<T>(v)`, `conversion_rounds<T>(v)`, `conversion_loses<T>(v)` | whether v is past T's limits, off its notch, either |
| `parse<T>(text)`, `parse_exact<T>(text)` | **e** a number from text; stored by T's policy, or exactly |

## Ranges: `<q/id.hpp>`

[Ranges and the STL](guide/ranges.md)

| Name | Is |
|---|---|
| `values<T>` | every value of T, in order |
| `num_range<T>`, `num_range<T>{first}` | the same as a type, from any start and once around |
| `cursor<T, Step>` | a loop variable that may stand one step past the last value |
| `end(c)` | a cursor's end |

## Text, random numbers, formats, mdspan

[Text](advanced/text.md), [formats](guide/grids.md#predefined-formats), [mdspan](advanced/mdspan.md)

| Name | Header | Does |
|---|---|---|
| `to_string(x)` | `<q/id/io.hpp>` | the exact value as text; also `<<`, `>>`, `std::format` |
| `to_string_debug(x)` | `<q/id/io.hpp>` | the value, the raw, its type and the grid |
| `uniform<T>(rng)` | `<q/id/random.hpp>` | a random value of T, each equally likely |
| `formats` | `<q/id/formats.hpp>` | namespace of the native formats: `uint8` … `int64`, `unorm8`, `uq8_8`, … |
| `extents_of<I, J>` | `<q/id/mdspan.hpp>` | the `std::extents` that index types span |
| `extent_index_t<E, r>`, `index_for<I, E, r>` | `<q/id/mdspan.hpp>` | the index type of an extent; whether a type stays inside one |
| `indices(m)` | `<q/id/mdspan.hpp>` | every index, the last one fastest |
| `value_accessor<E, T>`, `raw_accessor<E, R>` | `<q/id/mdspan.hpp>` | elements of type E on a buffer of plain values, or of raws |
| `sum(m)`, `dot(x, y)` | `<q/id/mdspan.hpp>` | exact; **e** with a named result |
| `matrix_product(A, B, C)`, `matrix_vector_product(A, x, y)` | `<q/id/mdspan.hpp>` | each element the exact sum of products, stored once |
| `transform_into(in, out, f)` | `<q/id/mdspan.hpp>` | out[idx] = f(in[idx]) |
| `mdspan_like` | `<q/id/mdspan.hpp>` | concept: a `std::mdspan` |

## Types read at run time: `<q/dynid.hpp>`

[Types read at run time](advanced/dynid.md)

| Name | Does |
|---|---|
| `dynid{text}`, `dynid{x}` | a number, quantity or point whose type is an id's text (the program's own), or `x`'s |
| `dynid::try_make(text)`, `dynid::try_make(text, v, F)`, `dynid::try_make(text, v, u, F)` | **e** the same for a text from outside, with a value, or a builtin number of the unit `u` |
| `dynid::parse(text, value_text, F)` | **e** the value from a text too |
| `x = y` | takes y's value and type |
| `x.store(v, F)`, `x.store(v, u, F)` | **e** a store that keeps x's type |
| `x.with(F) = v`, `x.on_error(ec, F) = v`, `x.with(F) += v` | **e** the same under other flags, or into an error channel |
| `x + y`, and `-`, `*`, `/`, `%` | **e** exact, of the type of the ids' result |
| `x.to<double>()`, `x.to<double>(u)`, `x.to<T>(F)` | **e** the nearest double, in the unit `u`; as an integer, a num, a quantity or a point |
| `x.type_text()` | the canonical text of its type |
| `x.swap(y)`, `dynid::result`, `dynid::status` | swaps; `std::expected<dynid, error>`, `std::expected<void, error>` |
| `id_text_error(text)` | where a type's text goes wrong and what was expected there; empty for a good one |
| `LIBQ_DYNID_TYPE_BITS` | how many of a dynid's 64 bits number its type: 10, or 4 to 20 |

## Math: namespace `q::math`, `<q/math.hpp>`

[Math](guide/math.md), [every function's domain](advanced/math-engine.md). Each is correctly rounded, onto a grid
that it deduces, `math::sin(x)`, onto a notch, `math::sin<per<1000>>(x)`, or onto a type, `math::sin<Out>(x)`.

| Name | Is |
|---|---|
| `math::sin`, `math::cos`, `math::tan`, `math::asin`, `math::acos`, `math::atan`, `math::atan2` | the angle in radians, or a quantity |
| `math::sinh`, `math::cosh`, `math::tanh`, `math::asinh`, `math::acosh`, `math::atanh` | hyperbolic |
| `math::exp`, `math::exp2`, `math::log`, `math::log2`, `math::log10` | exponential |
| `math::pow(x, y)`, `math::pow_base<B>(y)`, `math::pown<N>(x)` | xʸ; Bʸ of a constant base; xᴺ of a constant integer, x of any sign |
| `math::sqrt`, `math::cbrt`, `math::hypot` | roots |
| `math::abs`, `math::sign`, `math::copysign`, `math::floor`, `math::ceil`, `math::round`, `math::trunc`, `math::fmod` | exact |
| `math::unit_amplitude<K>` | the type [−1, 1] in steps of 1/K, for a sine |

### Counting: `<q/math/integer.hpp>`

| Name | Is |
|---|---|
| `math::factorial(n)` | n! |
| `math::binomial(n, k)`, `math::multinomial(a, b, …)` | the number of choices |
| `math::falling_factorial(n, k)`, `math::rising_factorial(n, k)` | n·(n − 1)⋯ and n·(n + 1)⋯, k factors |
| `math::gcd(a, b)`, `math::lcm(a, b)` | of whole numbers and fractions |

### Constants: `<q/math/constants.hpp>`

[Constants](advanced/constants.md). Each converts to any type and is rounded once, by that type.

| Name | Is |
|---|---|
| `math::pi`, `math::two_pi`, `math::half_pi`, `math::inv_pi`, `math::inv_sqrtpi` | π, 2π, π/2, 1/π, 1/√π |
| `math::e`, `math::ln2`, `math::ln10`, `math::log2e`, `math::log10e` | e and logarithms |
| `math::sqrt2`, `math::sqrt3`, `math::inv_sqrt2`, `math::inv_sqrt3`, `math::phi` | roots, the golden ratio |
| `math::egamma`, `math::catalan`, `math::zeta3` | Euler's γ, Catalan's constant, ζ(3) |
| `math::constant` | their type |

## Units: `<q/units.hpp>`

[Units](guide/units.md), [the units model](advanced/units-model.md)

| Name | Does |
|---|---|
| `Q{5, si::metre}`, `5_q * si::metre` | make a quantity |
| `q.in(u)` | the same quantity in unit u |
| `q.numerical_value_in(u)` | its number in unit u |
| `value_cast<Out>(q)`, `value_cast<u, Out>(q)` | **e** the quantity on another type, and in another unit |
| `kind_cast<K>(q)` | the quantity as another kind of its dimension |
| `pow<N>(x)`, `square(u)`, `cubic(u)`, `inverse(u)` | powers of units and quantities |
| `point<u>(v)`, `delta<u>(v)` | a point on u's scale, a difference |
| `p.point_in(u)`, `p.point_for(o)` | a point in another unit, or from another origin |
| `p.quantity_from(o)`, `p.quantity_from_origin()`, `p.quantity_from_zero()` | the distance from an origin, from the point type's own, from the absolute zero |
| `quantity_key<R, Rep>`, `point_key<R, O, Rep>` | the `key` of a quantity or point type computed from its parts |
| `si`, `isq` | namespaces of the units and of the kinds |
| `units::one`, `units::percent`, `units::per_mille` | units without a dimension |
| `units::international` | namespace of yd, ft, in, …, `<q/units/international.hpp>` |
| `constants`, `units::si2019`, `units::codata2022` | namespaces of the physical constants and of their units, `<q/units/constants.hpp>` |
| `units` | the namespace where a unit of your own goes, so that a type's text finds it |

### Units of your own: `<q/units/core.hpp>`

| Name | Declares |
|---|---|
| `unit<"ftm", 1.8288_q * si::metre>` | a unit, by its symbol and value |
| `base_unit<"EUR", "currency">`, `base_dimension<"currency">` | a unit that mixes with nothing else; its dimension alone |
| `kind<"depth", isq::length>`, `origin<…>` | a kind of quantity, an origin of points |
| `basis_vector<"e₁", geometric<+1>>`, `inner`, `polynomial` | a basis vector, and how it multiplies |
| `unit_options`, `kind_options` | the options of a unit and of a kind |
| `prefix_t` | the type of a prefix such as `si::kilo` |
| `defined_by<def>`, `unit_def`, `kind_def`, `origin_def`, `basis_vector_def`, `definition` | a definition as an object of its own, for short names in messages |

### Taking units apart

| Name | Is |
|---|---|
| `unit_t`, `kind_t`, `origin_t`, `reference_t` | the types of units, kinds, origins and "kind in a unit" |
| `unit_value`, `dimension`, `magnitude`, `recipe`, `reference`, `origin_ref` | what these hold, as values |
| `unit_type<U>` | the tag of a unit value: `q.in(unit_type<Q::unit>{})` |
| `unit_key` | a unit value reduced to one spelling, `unit_t`'s argument |
| `dimension_of(u)`, `magnitude_of(u)`, `kind_of(u)`, `reference_of(u)` | the parts of a unit |
| `dim_one` | the dimension of a plain number |
| `pi` | π as a factor of a unit |

### With other headers

| Name | Header | Does |
|---|---|---|
| `to_string(q)`, `parse<Q>(text)` | `<q/units/io.hpp>` | text with the unit |
| `unit_symbol(u)`, `text_encoding::ascii` | `<q/units/io.hpp>` | a unit's symbol, in UTF-8 or ASCII |
| `value_cast<si::radian, Out>(q)` | `<q/units/math.hpp>` | **e** a conversion across π, rounded once |
| `math::atan2`, `math::hypot`, `math::gcd`, `math::lcm` | `<q/units/math.hpp>` | of two quantities, as all of `q::math` |
| `uniform<Q>(rng)` | `<q/units/random.hpp>` | a random quantity |
| `view_in(m, u)` | `<q/units/mdspan.hpp>` | an mdspan of quantities, read in unit u |

## Levels: namespace `q::units`, `<q/units/levels.hpp>`

[Levels](advanced/levels.md)

| Name | Is |
|---|---|
| `units::to_linear<Out>(level)`, `units::to_level<Out>(x)` | **e** a level's ratio or quantity, and back |
| `units::power_sum<Out>(a, b)` | **e** the level of two sources together |
| `units::decibel`, `units::bel` | ratios |
| `units::dBW`, `units::dBm`, `units::one_watt`, `units::one_milliwatt` | power levels and their references |
| `units::dBV`, `units::dBmV`, `units::dBuV`, `units::one_volt`, `units::one_millivolt`, `units::one_microvolt` | field levels |
| `units::dBSPL`, `units::twenty_micropascal` | the sound pressure level |
| `units::octave`, `units::semitone`, `units::cent` | frequency ranges |
| `units::level_reference<O>` | the quantity of 0 dB, to specialize for a reference of your own |

## Geometric algebra: `<q/units/geoalg.hpp>`

[Geometric algebra](advanced/geometric-algebra.md)

| Name | Is |
|---|---|
| `multivector<…>`, `multivector_like` | a sum of quantities of different blades, and its concept |
| `value_cast<M>(x)`, `value_cast<M>(x, F)` | **e** x as the multivector type M, each part stored |
| `m.parts`, `m.in(u)` | its parts, each in unit u |
| `wedge(a, b)`, `regressive(a, b, I)` | the outer product, and the regressive one |
| `left_contraction(a, b)`, `right_contraction(a, b)`, `scalar_product(a, b)` | the inner products |
| `reverse(x)`, `involute(x)`, `conjugate(x)` | a sign for each grade |
| `grade<K>(x)`, `part(x, u)` | the parts of grade K, the coefficient of a blade |
| `dual(x, I)`, `complement(x, I)`, `uncomplement(x, I)` | duals |
| `squared_norm(x)`, `inverse(x)` | the norm, **e** the inverse |
| `sandwich(V, x)`, `rotate(R, x)` | a versor or a rotor acting on x |
| `math::exp(x)`, `math::log(x)`, `math::sqrt(x)` | of a bivector, a rotor and a complex number |

## Polynomials: `<q/units/polynomial.hpp>`

[Polynomials](advanced/polynomials.md)

| Name | Is |
|---|---|
| `substitute(p, x, a)` | p with x replaced by a number, a quantity or a polynomial |
| `derivative(p, x)`, `antiderivative(p, x)` | the calculus |
| `divmod(p, d)` | quotient and remainder in one variable |
