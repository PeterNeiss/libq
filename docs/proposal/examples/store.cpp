// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
// Tour: a store is proven by the types, or it names what happens to a value that does not fit.
#include "qty.hpp"

#include <q/id.hpp>

using namespace q;

template <class T, class V>
concept storable = requires(T& t, const V& v) { t = v; };

int read() { return 150; }

int main() {
    // [listing]
    using level = qty<"[0..100]">;
    int n = read();  // 150, known at run time only

    level a = 50;                                          // a constant: checked while compiling
    level b = qty<"[10..20]">{15};                         // proven: every value fits
    // level c = n;                              // ill-formed: nothing says what happens to 150
    level d{n, clamp};                                     // 100
    auto  e = level::try_make(n);                          // expected<level, error>: error::overflow
    error ec{};
    a.on_error(ec) = n;                                    // ec == error::overflow; a keeps 50
    a.on_error([](level& x, error, auto) { x = 0; }) = n;  // 0: an alternative value
    // [/listing]
    static_assert(!storable<level, qty<"[0..200]">> && storable<level, qty<"[10..20]">>);
    if (a != 0 || b != 15 || d != 100 || e.has_value() || e.error() != error::overflow || ec != error::overflow)
        return 1;
    return 0;
}
