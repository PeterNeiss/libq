# libq on Compiler Explorer

Compiler Explorer can include one file from a URL. This branch has libq in one header for that, and nothing else
uses it: programs take the library from [main](https://github.com/PeterNeiss/libq).

| Header | Contents |
|---|---|
| `libq-<version>.hpp` | a release of libq: numbers, math functions, quantities, text output |
| `mp-units-libq-<commit>.hpp` | [the fork of mp-units](https://github.com/PeterNeiss/mp-units/tree/libq) whose quantity takes a libq number, with libq |

`generate.sh` writes them. A published file is never changed, as links include it. The programs of the links are in
[`examples`](examples). They need GCC 16 with `-std=c++26 -freflection`.

libq is under the Apache License 2.0 with LLVM exceptions, mp-units under the MIT License. Each header starts with its
notices.
