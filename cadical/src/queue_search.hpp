#ifndef _queue_search_hpp_INCLUDED
#define _queue_search_hpp_INCLUDED

#include "queue.hpp"

namespace CaDiCaL {

// The cursor starts at a live variable and its predecessor chain contains
// an unassigned variable. The caller accounts for the skipped assignments
// and updates the queue cursor and bump stamp together.
inline int queue_search (const signed char *values, const Link *links,
                         int cursor, [[maybe_unused]] int max_var,
                         int64_t &searched) {
  assert (0 < cursor && cursor <= max_var);
  while (values[cursor]) {
    cursor = links[cursor].prev;
    ++searched;
    assert (0 < cursor && cursor <= max_var);
  }
  return cursor;
}

} // namespace CaDiCaL

#endif
