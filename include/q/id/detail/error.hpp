// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_DETAIL_ERROR_HPP
#define LIBQ_ID_DETAIL_ERROR_HPP

#include <q/id/detail/config.hpp>
#include <algorithm>
#include <cstdint>

// <stdexcept> backs error_exception, the diagnostic of a failed check in a constant expression, and is included only
// with exceptions on; nothing throws at run time. A hosted build's default handler needs <cstdio> and <cstdlib>.
// Messages are static strings.
#if LIBQ_HAS_EXCEPTIONS // (config.hpp)
  #include <stdexcept>
  #include <string>
#endif
#if __STDC_HOSTED__
  #include <cstdio>
  #include <cstdlib>
#endif

// Error codes and the failure handler.
// A failure that a program can expect is a value (a std::expected, an error&, an on_error hook).
// What is left, a broken precondition (a cursor past its end) or a library bug, goes through detail::raise
// to the installed error_handler, by default one that prints and aborts, or traps when freestanding.
// In a constant expression a failed check is a compile error that names it.
namespace q
{
  enum class error
  {
    domain_error = 1, // an argument outside a function's mathematical domain
    division_by_zero, // a zero divisor
    overflow,         // a value past its destination's range
    rounding_error,   // a value off the grid (between notches)
    not_finite,       // a non-finite double input (NaN, Inf)
    invalid_format,   // text that is not a number (parse, operator>>)
    missing_unit,     // a quantity's text without its unit: "12.5" for metres
    unknown_unit,     // a unit's text that names no unit visible at the call
    incompatible_unit // another dimension or kind, a factor of π, another absolute origin
  };

  // The errors of a run of checked operations, each code once: the channel x.on_error(set).
  // A store onto an integer grid records without a branch, so an element-wise loop vectorizes.
  // (An error& keeps the first error, which takes a branch.)
  class error_set
  {
  public:
    constexpr error_set() = default;

    [[nodiscard]] constexpr bool empty() const { return (Bits[0] | Bits[1]) == 0; }
    constexpr explicit           operator bool() const { return !empty(); }
    [[nodiscard]] constexpr bool contains(error e) const
    {
      return ((unsigned{Bits[byte(e)]} >> bit(e)) & 1u) != 0;
    }

    constexpr void insert(error e) { record(true, e); }
    constexpr void record(bool failed, error e)
    {
      Bits[byte(e)] = static_cast<std::uint8_t>(Bits[byte(e)] | (failed ? 1u << bit(e) : 0u));
    }

  private:
    // (Bytes, so that a loop over bytes that records into the set keeps its lanes.)
    static constexpr unsigned byte(error e) { return static_cast<unsigned>(e) / 8; }
    static constexpr unsigned bit(error e) { return static_cast<unsigned>(e) % 8; }

    std::uint8_t Bits[2]{};
  };

  // The static message of a code, a null-terminated literal: the one source for every error path.
  constexpr const char* error_message(error e) noexcept
  {
    switch (e)
    {
      case error::domain_error:
        return "argument outside the function's domain";
      case error::division_by_zero:
        return "division by zero";
      case error::overflow:
        return "value does not fit its range";
      case error::rounding_error:
        return "value is not on the grid";
      case error::not_finite:
        return "non-finite floating-point value";
      case error::invalid_format:
        return "malformed number";
      case error::missing_unit:
        return "number without its unit";
      case error::unknown_unit:
        return "unknown unit";
      case error::incompatible_unit:
        return "unit does not convert exactly to the quantity's";
    }
    return "unknown libq error";
  }

#if LIBQ_HAS_EXCEPTIONS
  // Thrown only in constant evaluation, where an uncaught exception is a compile error that prints its what().
  namespace detail
  {
    struct error_exception : std::runtime_error
    {
      error Code;
      constexpr explicit error_exception(error c) : std::runtime_error(error_message(c)), Code(c) {}
      // The text from an iterator pair: std::string's const char* constructors test the pointer for null,
      // which GCC 16 under ASan cannot do on a template argument's address (fail_hard's Msg).
      constexpr error_exception(error c, const char* what)
        : std::runtime_error(std::string(what, what + std::char_traits<char>::length(what))), Code(c) {}
    };
  } // namespace detail
#endif

  // The handler must not return; if it does, raise traps.
  using error_handler_t = void (*)(error code, const char* what);

  namespace detail
  {
    [[noreturn]] [[gnu::cold]] [[gnu::noinline]] inline void default_error_handler(error code, const char* what)
    {
#if __STDC_HOSTED__
      std::fputs("libq: ", stderr);
      std::fputs(what ? what : error_message(code), stderr);
      std::fputs("\n", stderr);
      std::abort();
#else
      (void)code;
      (void)what;
      __builtin_trap();
#endif
    }

    // One per program. Read and written atomically, by the compiler's builtins
    // (<atomic> would cost every program its include), so one thread may install a handler while another raises.
    // Default visibility, so that shared libraries built with -fvisibility=hidden share it.
    [[gnu::visibility("default")]] inline error_handler_t g_error_handler{&default_error_handler};
  } // namespace detail

  // Installs a handler and returns the previous one; null restores the default.
  inline error_handler_t set_error_handler(error_handler_t h) noexcept
  {
    return __atomic_exchange_n(&detail::g_error_handler, h ? h : &detail::default_error_handler, __ATOMIC_ACQ_REL);
  }

  inline error_handler_t get_error_handler() noexcept
  {
    return __atomic_load_n(&detail::g_error_handler, __ATOMIC_ACQUIRE);
  }

  namespace detail
  {
    // A failed check in a constant expression without exceptions: a compile error naming the code.
    [[noreturn]] constexpr void constexpr_error_of(error code);

    // The failure path, cold and not inlined, so that it is emitted once.
    // In constant evaluation it throws an error_exception, whose text is `what`.
    [[noreturn]] [[gnu::cold]] [[gnu::noinline]] constexpr void raise(error code, const char* what = nullptr)
    {
      if consteval
      {
#if LIBQ_HAS_EXCEPTIONS
        if (what == nullptr)
          throw error_exception(code);
        throw error_exception(code, what);
#else
        (void)what;
        constexpr_error_of(code);
#endif
      }
      get_error_handler()(code, what ? what : error_message(code));
      __builtin_trap(); // the handler must not return; trap if it did
    }

    // A diagnostic of constant evaluation only: a template argument carries the message into the type,
    // so the text shows in the instantiation, also under -fno-exceptions.
    template <unsigned N>
    struct fixed_string
    {
      char Data[N]{};
      constexpr fixed_string(const char (&s)[N]) { std::copy_n(s, N, Data); }
    };

    template <fixed_string Msg>
    [[noreturn]] [[gnu::cold]] [[gnu::noinline]] inline void constexpr_error()
    {
      raise(error::overflow, Msg.Data);
    }

    constexpr void constexpr_error_of(error code)
    {
      switch (code)
      {
        case error::overflow:
          constexpr_error<"libq: a value does not fit its range (overflow) in a constant expression">();
        case error::rounding_error:
          constexpr_error<"libq: a value is not on the grid's notch (rounding_error) in a constant expression">();
        case error::division_by_zero:
          constexpr_error<"libq: division by zero in a constant expression">();
        case error::not_finite:
          constexpr_error<"libq: a non-finite floating-point value (not_finite) in a constant expression">();
        case error::invalid_format:
          constexpr_error<"libq: malformed number text (invalid_format) in a constant expression">();
        case error::missing_unit:
          constexpr_error<"units: a number without its unit (missing_unit) in a constant expression">();
        case error::unknown_unit:
          constexpr_error<"units: an unknown unit (unknown_unit) in a constant expression">();
        case error::incompatible_unit:
          constexpr_error<"units: a unit that does not convert exactly (incompatible_unit) in a constant "
                          "expression">();
        default:
          constexpr_error<"libq: argument outside the function's domain (domain_error) in a constant expression">();
      }
    }

    // A checked path's hard failure: Msg as the diagnostic in constant evaluation, else raised with the code.
    // It throws without raise's null test, since GCC 16 under ASan cannot compare a template argument's address.
    template <fixed_string Msg>
    [[noreturn]] constexpr void fail_hard(error code)
    {
      if consteval
      {
#if LIBQ_HAS_EXCEPTIONS
        throw error_exception(code, Msg.Data);
#else
        constexpr_error<Msg>();
#endif
      }
      raise(code, Msg.Data);
    }

    // A checked store that fails in a constant expression: what happened, and the fix.
    inline constexpr fixed_string store_outside_text{
      "libq: a checked store in a constant expression is outside the grid's interval - widen the interval, or "
      "store with clamp or wrap"};
    inline constexpr fixed_string store_off_notch_text{
      "libq: a checked store in a constant expression is not on the grid's notch - write the value exactly "
      "(3.49_q, \"1/3\"_q), or store with a rounding policy"};
    [[noreturn]] constexpr void store_failure(error code)
    {
      if (code == error::overflow)
        fail_hard<store_outside_text>(code);
      if (code == error::rounding_error)
        fail_hard<store_off_notch_text>(code);
      raise(code);
    }
  } // namespace detail
} // namespace q

#endif // LIBQ_ID_DETAIL_ERROR_HPP
