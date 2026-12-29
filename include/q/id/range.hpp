// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef LIBQ_ID_RANGE_HPP
#define LIBQ_ID_RANGE_HPP

#include <q/id/detail/config.hpp>

#include <q/id/compare.hpp> // the num type and its comparisons

#include <compare>
#include <cstddef>
#include <iterator>
#include <limits>
#include <ranges>

// num_range<N>: the values of N as a range that starts anywhere and wraps once, and values<T>,
// every value of T from Lower. It walks by notch index and computes each value exactly.
// Up to PTRDIFF_MAX values it is a random-access sized view; past that (uint64, a grid past 64 bits)
// a bidirectional view without a size.
// It is a borrowed range: its iterators never refer to it. operator* returns by value,
// so iterator_category is input_iterator_tag, and iterator_concept carries the capability.
namespace q
{
  template <num_like N, class V = N>
    requires(notch_of<N> != 0)
  struct num_range : std::ranges::view_interface<num_range<N, V>>
  {
    using number_type = N;
    using value_type  = V; // number_type, or a quantity on it
    // Random access while end() − begin(), a std::ptrdiff_t, can be the count.
    static constexpr bool random_access =
      detail::max_index_representable(grid_of<N>)
      && detail::max_index_of<number_type> < static_cast<std::uint64_t>(std::numeric_limits<std::ptrdiff_t>::max());
    static constexpr std::size_t slot_count =
      random_access ? static_cast<std::size_t>(detail::max_index_of<number_type> + 1) : 0;

  private:
    // The value at a slot (an offset from Lower).
    template <class S>
    static constexpr value_type value_at(const S& slot)
    {
      const auto n{number_type::from_raw(detail::raw_of_slot<number_type>(slot), unsafe)};
      if constexpr (std::same_as<V, number_type>)
        return n;
      else
        return detail::carrier<V>::make(n);
    }

    // The slot and position in 32 bits where the count fits: a loop then vectorizes in 32-bit lanes, twice as many.
    static constexpr bool narrow = slot_count <= 0x7fff'ffff;
    using slot_t = std::conditional_t<narrow, std::uint32_t, std::size_t>;
    using pos_t  = std::conditional_t<narrow, std::int32_t, std::ptrdiff_t>;

    struct counted_iterator
    {
      using iterator_concept  = std::random_access_iterator_tag;
      using iterator_category = std::input_iterator_tag;
      using value_type        = V;
      using difference_type   = std::ptrdiff_t;

      slot_t Start{0}; // slot of the first element (the range wraps past the top)
      pos_t  Pos{0};   // position in [0, slot_count]; the loop variable

      constexpr counted_iterator() = default;
      constexpr counted_iterator(std::size_t s, std::ptrdiff_t p)
        : Start{static_cast<slot_t>(s)}, Pos{static_cast<pos_t>(p)} {}

      // Grid slot of this position: Start + Pos, wrapped once (no overflow).
      constexpr std::size_t slot() const
      {
        constexpr slot_t count{static_cast<slot_t>(slot_count)};
        const slot_t     p{static_cast<slot_t>(Pos)};
        return p < count - Start ? Start + p : p - (count - Start);
      }

      [[nodiscard]] constexpr value_type operator*() const { return value_at(slot()); }

      [[nodiscard]] constexpr value_type operator[](difference_type n) const { return *(*this + n); }

      constexpr counted_iterator& operator++()
      {
        ++Pos;
        return *this;
      }
      constexpr counted_iterator operator++(int)
      {
        auto t{*this};
        ++Pos;
        return t;
      }
      constexpr counted_iterator& operator--()
      {
        --Pos;
        return *this;
      }
      constexpr counted_iterator operator--(int)
      {
        auto t{*this};
        --Pos;
        return t;
      }
      constexpr counted_iterator& operator+=(difference_type n)
      {
        Pos = static_cast<pos_t>(Pos + n);
        return *this;
      }
      constexpr counted_iterator& operator-=(difference_type n)
      {
        Pos = static_cast<pos_t>(Pos - n);
        return *this;
      }

      [[nodiscard]] constexpr counted_iterator operator+(difference_type n) const
      {
        auto t{*this};
        t += n;
        return t;
      }
      [[nodiscard]] constexpr counted_iterator operator-(difference_type n) const
      {
        auto t{*this};
        t -= n;
        return t;
      }
      [[nodiscard]] friend constexpr counted_iterator operator+(difference_type n, counted_iterator it)
      {
        return it + n;
      }

      [[nodiscard]] constexpr difference_type operator-(counted_iterator o) const
      {
        return static_cast<difference_type>(Pos) - o.Pos;
      }
      [[nodiscard]] constexpr bool operator==(counted_iterator o) const { return Pos == o.Pos; }
      [[nodiscard]] constexpr auto operator<=>(counted_iterator o) const { return Pos <=> o.Pos; }
    };

    // Past PTRDIFF_MAX values: the slot and position in a signed wide integer that holds the count.
    using wide_pos_t = detail::wide_sint<detail::limbs_for_bits(grid_of<N>.slot_bits() + 2)>;
    static constexpr wide_pos_t pos_count = static_cast<wide_pos_t>(grid_of<N>.step_count() + detail::grid_int{1});

    struct stepping_iterator
    {
      using iterator_concept  = std::bidirectional_iterator_tag;
      using iterator_category = std::input_iterator_tag;
      using value_type        = V;
      using difference_type   = std::ptrdiff_t; // no distance is formed

      wide_pos_t Start{0}; // slot of the first element (the range wraps past the top)
      wide_pos_t Pos{0};   // position in [0, slot count]

      [[nodiscard]] constexpr value_type operator*() const
      {
        const wide_pos_t s{Start + Pos}; // wrapped once: both below the count
        return value_at(pos_count < s || pos_count == s ? s - pos_count : s);
      }
      constexpr stepping_iterator& operator++()
      {
        Pos = Pos + wide_pos_t{1};
        return *this;
      }
      constexpr stepping_iterator operator++(int)
      {
        auto t{*this};
        ++*this;
        return t;
      }
      constexpr stepping_iterator& operator--()
      {
        Pos = Pos - wide_pos_t{1};
        return *this;
      }
      constexpr stepping_iterator operator--(int)
      {
        auto t{*this};
        --*this;
        return t;
      }
      [[nodiscard]] constexpr bool operator==(const stepping_iterator& o) const { return Pos == o.Pos; }
    };
    using start_t = std::conditional_t<random_access, std::size_t, wide_pos_t>;

    // A grid value's notch index: its raw's offset (a wide index raw is it).
    static constexpr start_t start_of(const number_type& start)
    {
      if constexpr (detail::wide_index_storage<number_type>)
        return static_cast<start_t>(start.raw());
      else
        return static_cast<start_t>(detail::raw_offset<number_type>(start.raw()));
    }

  public:
    using iterator = std::conditional_t<random_access, counted_iterator, stepping_iterator>;

    start_t StartIndex{0};

    constexpr num_range() = default;
    constexpr num_range(number_type start) : StartIndex{start_of(start)} {}

    constexpr iterator begin() const
    {
      if constexpr (random_access)
        return {StartIndex, 0};
      else
        return {StartIndex, wide_pos_t{0}};
    }
    constexpr iterator end() const
    {
      if constexpr (random_access)
        return {StartIndex, static_cast<std::ptrdiff_t>(slot_count)};
      else
        return {StartIndex, pos_count};
    }

    constexpr std::size_t size() const
      requires random_access
    {
      return slot_count;
    }
  };

  // values<T>: every value of T, Lower to Upper; of a quantity type, as quantities. A cursor has none:
  // its grid ends past T's Upper.
  template <detail::carries_number T>
    requires(notch_of<detail::carried_number_t<T>> != 0
             && !has_flag(policy_of<detail::carried_number_t<T>>, detail::cursor_marker))
  inline constexpr num_range<detail::carried_number_t<T>, T> values{};

} // namespace q

template <class N, class V>
inline constexpr bool std::ranges::enable_borrowed_range<q::num_range<N, V>> = true;

#endif // LIBQ_ID_RANGE_HPP
