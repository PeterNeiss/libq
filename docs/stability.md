# What may change between releases

libq is under development, and a release may change a name, a signature or a rule. This
page says what that has meant so far, what you can rely on, and how to write code that an
upgrade does not disturb.

## In short

| | May a release change it? |
|---|---|
| the value of a result | no, but to correct a wrong one |
| the bits of a `math::` function's result | no, but to correct a wrong one ([determinism](advanced/determinism.md)) |
| what compiles, and names | yes, with an entry under "Upgrading" in the [changelog](../CHANGELOG.md) |
| the type of a deduced result | yes, with an entry; it stays able to hold every result |
| the raw of a type, and its size | yes, with an entry |
| the wording of a diagnostic, the text of `error_message` | yes |
| `detail` namespaces and headers | at any time, without a word |

There is no stable binary interface. The library is header-only, so build all of a
program with one version.

## How a change arrives

- Only a release that raises the middle number changes a public name or rule: 0.15.0 to
  0.16.0. So far every release has raised it, and all but three needed a change in some
  programs.
- The changelog starts each release with **Upgrading from** the one before: what to look
  for, and a table of old and new spellings.
- **An old spelling does not linger.** There are no deprecated twins. A spelling that is
  gone does not compile, and where a mistake is likely the message names the new one.
- **A change of meaning under the same spelling is avoided**, since no compiler finds it. It
  has happened where the old meaning was a trap. It then comes first under "Upgrading", with
  what to search for: the raws of signed Q formats in 0.16.0, for instance.

The last five releases:

| Release | What an upgrade had to change |
|---|---|
| 0.19.0 | nothing |
| 0.18.0 | geometric algebra: a `*` after an `inverse` or a quotient that cannot fail; parts that can only be 0 |
| 0.17.0 | nothing |
| 0.16.0 | code that reads `raw()` of a signed grid with a fractional notch; a `*` after a `mul<Out>` that cannot fail |
| 0.15.0 | flags became arguments: `T::try_make(v, clamp)` for `T::try_make<clamp>(v)` |

## Writing code that lasts

- **Pin a release**, by its tag or its commit, and upgrade on purpose. `main` is where changes
  land first.
- **Let types be deduced, or name what you need.** `auto` follows a result type that changed.
  A named type states your requirement, and the store into it is checked or does not compile.
- **Do not store raws.** To save a number, write its value, as text or with `x.to<T>()`, or its
  `step()`, which counts from the lower limit whatever the raw is. A raw belongs in a file only
  where the format is given from outside, as Q15 audio is: then a test should compare
  `sizeof` and the raw of one known value.
- **Do not test the text of a diagnostic or an error.** Test the code, `error::overflow`.
- **Stay out of `detail`.** If you need something from there, that is a gap in the library:
  please [open an issue](https://github.com/PeterNeiss/libq/issues).

## The parts that change most

The number (`<q/id.hpp>`) and its policies have been in use the longest, and the reports, casts
and flags around them were reviewed as a whole for 0.15.0. Quantities follow the same rules, and
their catalog of units grows. Levels, polynomials and geometric algebra are younger. They have the
fewest users, so expect more changes there.

The compiler matters too: libq needs C++26 with reflection. A new GCC or an
[experimental Clang](advanced/clang.md) may ask for changes that no user sees.
