# Building with Clang

No released Clang has C++26 static reflection. `libq` compiles with
[a fork](https://github.com/PeterNeiss/clang-p2996) of
[Bloomberg's experimental Clang](https://github.com/bloomberg/clang-p2996), which
adds the parts of C++26 that `libq` needs. It is a Clang 21, as experimental as the
original, and it comes with its own standard library, libc++. Its page has a prebuilt
one for x86-64 Linux and says how to build it. GCC 16 stays the compiler to use for
anything but trying `libq` with Clang.

## Compile a program

With CMake, name the compiler. The `libq::libq` target adds the options:

```bash
cmake -B build -DCMAKE_CXX_COMPILER=<clang>/bin/clang++ -DCMAKE_CXX_STANDARD=26 \
      -DCMAKE_CXX_FLAGS=-stdlib=libc++ -DCMAKE_CXX_SCAN_FOR_MODULES=OFF
```

By hand, raise Clang's limits of constant evaluation, which are lower than GCC's:

```bash
clang++ -std=c++26 -freflection -stdlib=libc++ -fconstexpr-steps=2000000000 \
        -fconstexpr-depth=2000 -fbracket-depth=2000 -I include app.cpp
```

Link with `-L$lib -Wl,-rpath,$lib`, where `lib` is
`<clang>/lib/x86_64-unknown-linux-gnu`: libc++ is there, and a program has to find it at
run time too.

## What differs

- **The results do not.** Every certified math pair has the same hash as with GCC
  ([determinism](determinism.md)).
- **Messages.** A checked store that fails in a constant expression is an error too,
  but Clang shows only the first words of the reason. The named reasons of rejected
  operations are the same ([reading compiler errors](diagnostics.md)).
- **The standard library.** libc++ 21 has no `std::submdspan`, `<stdfloat>`,
  `std::views::zip_transform`, `std::views::enumerate` or `std::views::stride`. `libq`
  uses none of them itself; two of its examples do.
- **The gdb printers** read type names as GCC writes them.
