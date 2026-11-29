#ifndef _vec_hpp_INCLUDED
#define _vec_hpp_INCLUDED

#include <cassert>
#include <cstddef>

namespace CaDiCaL {

// Minimal, zero-overhead dynamic array for trivially copyable / value types
// (MiniSat/Kissat style). Provides the std::vector subset used by CaDiCaL's
// core data structures while avoiding heavy C++ standard library headers so
// core modules translate cleanly and compactly through cpp2v / BRiCk.

template <typename T> class Vec {
  T *buf;
  size_t len;
  size_t cap;

  void grow (size_t min_cap) {
    size_t new_cap = cap ? cap * 2 : 4;
    if (new_cap < min_cap)
      new_cap = min_cap;
    T *new_buf = new T[new_cap];
    for (size_t i = 0; i < len; i++)
      new_buf[i] = buf[i];
    delete[] buf;
    buf = new_buf;
    cap = new_cap;
  }

public:
  typedef T value_type;
  typedef T *iterator;
  typedef const T *const_iterator;

  Vec () : buf (nullptr), len (0), cap (0) {}

  explicit Vec (size_t n) : buf (nullptr), len (0), cap (0) { resize (n); }

  Vec (size_t n, const T &val) : buf (nullptr), len (0), cap (0) {
    resize (n, val);
  }

  Vec (const Vec &other) : buf (nullptr), len (0), cap (0) {
    if (other.len > 0) {
      buf = new T[other.len];
      for (size_t i = 0; i < other.len; i++)
        buf[i] = other.buf[i];
      len = other.len;
      cap = other.len;
    }
  }

  Vec (Vec &&other) noexcept
      : buf (other.buf), len (other.len), cap (other.cap) {
    other.buf = nullptr;
    other.len = 0;
    other.cap = 0;
  }

  Vec &operator= (const Vec &other) {
    if (this == &other)
      return *this;
    if (other.len > cap) {
      delete[] buf;
      buf = new T[other.len];
      cap = other.len;
    }
    for (size_t i = 0; i < other.len; i++)
      buf[i] = other.buf[i];
    len = other.len;
    return *this;
  }

  Vec &operator= (Vec &&other) noexcept {
    if (this == &other)
      return *this;
    delete[] buf;
    buf = other.buf;
    len = other.len;
    cap = other.cap;
    other.buf = nullptr;
    other.len = 0;
    other.cap = 0;
    return *this;
  }

  ~Vec () { delete[] buf; }

  size_t size () const { return len; }
  size_t capacity () const { return cap; }
  bool empty () const { return len == 0; }

  T *data () { return buf; }
  const T *data () const { return buf; }

  T &operator[] (size_t i) {
    assert (i < len);
    return buf[i];
  }
  const T &operator[] (size_t i) const {
    assert (i < len);
    return buf[i];
  }

  T &front () {
    assert (len > 0);
    return buf[0];
  }
  const T &front () const {
    assert (len > 0);
    return buf[0];
  }

  T &back () {
    assert (len > 0);
    return buf[len - 1];
  }
  const T &back () const {
    assert (len > 0);
    return buf[len - 1];
  }

  iterator begin () { return buf; }
  iterator end () { return buf + len; }
  const_iterator begin () const { return buf; }
  const_iterator end () const { return buf + len; }
  const_iterator cbegin () const { return buf; }
  const_iterator cend () const { return buf + len; }

  void reserve (size_t new_cap) {
    if (new_cap > cap)
      grow (new_cap);
  }

  void push_back (const T &val) {
    if (len == cap)
      grow (len + 1);
    buf[len++] = val;
  }

  template <typename... Args> void emplace_back (Args &&...args) {
    if (len == cap)
      grow (len + 1);
    buf[len++] = T (static_cast<Args &&> (args)...);
  }

  void pop_back () {
    assert (len > 0);
    len--;
  }

  void clear () { len = 0; }

  void resize (size_t new_len) {
    if (new_len > cap)
      grow (new_len);
    for (size_t i = len; i < new_len; i++)
      buf[i] = T ();
    len = new_len;
  }

  void resize (size_t new_len, const T &val) {
    if (new_len > cap)
      grow (new_len);
    for (size_t i = len; i < new_len; i++)
      buf[i] = val;
    len = new_len;
  }

  void shrink_to_fit () {
    if (len == cap)
      return;
    if (len == 0) {
      delete[] buf;
      buf = nullptr;
      cap = 0;
    } else {
      T *new_buf = new T[len];
      for (size_t i = 0; i < len; i++)
        new_buf[i] = buf[i];
      delete[] buf;
      buf = new_buf;
      cap = len;
    }
  }

  void swap (Vec &other) noexcept {
    T *tb = buf;
    buf = other.buf;
    other.buf = tb;
    size_t tl = len;
    len = other.len;
    other.len = tl;
    size_t tc = cap;
    cap = other.cap;
    other.cap = tc;
  }
};

} // namespace CaDiCaL

#endif
