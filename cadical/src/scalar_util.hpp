#ifndef _scalar_util_hpp_INCLUDED
#define _scalar_util_hpp_INCLUDED

#include <cassert>
#include <cstddef>
#include <cstdint>

namespace CaDiCaL {

// Pure scalar utility functions independent from STL containers and 'Internal'.
// Extracted into a standalone header so core data structures and BRiCk
// verification translation units remain free of heavy STL headers.

inline double relative (double a, double b) { return b ? a / b : 0; }
inline double percent (double a, double b) { return relative (100 * a, b); }
inline signed char sign (int lit) { return (lit > 0) - (lit < 0); }
inline unsigned bign (int lit) { return 1 + (lit < 0); }

inline bool is_power_of_two (size_t n) {
  return n > 0 && !(n & (n - 1));
}

inline bool contained (int64_t c, int64_t l, int64_t u) {
  return l <= c && c <= u;
}

inline bool aligned (size_t n, size_t alignment) {
  assert (is_power_of_two (alignment));
  const size_t mask = alignment - 1;
  return !(n & mask);
}

inline size_t align (size_t n, size_t alignment) {
  size_t res = n;
  assert (is_power_of_two (alignment));
  const size_t mask = alignment - 1;
  if (res & mask)
    res = (res | mask) + 1;
  assert (aligned (res, alignment));
  return res;
}

inline bool parity (unsigned a) {
  assert (sizeof a == 4);
  unsigned tmp = a;
  tmp ^= (tmp >> 16);
  tmp ^= (tmp >> 8);
  tmp ^= (tmp >> 4);
  tmp ^= (tmp >> 2);
  tmp ^= (tmp >> 1);
  return tmp & 1;
}

} // namespace CaDiCaL

#endif
