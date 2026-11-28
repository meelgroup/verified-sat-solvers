/* Explicit C spellings for primitive/option inline source operations.
 * The registry parameter is the C representation of the source function-static
 * environment. Descriptor strings/values keep the original borrowed lifetimes. */
#ifndef MINISAT_C_INLINE_H
#define MINISAT_C_INLINE_H
#include "minisat_types.h"
#include "minisat_options.h"
#include "minisat_io.h"
#include <limits.h>
#include <string.h>
static inline void ms_option_destroy(MsOption *option) { (void)option; }
static inline int ms_var_to_int(int value) { return value; }
static inline bool ms_lit_not_equal(MsLit a,MsLit b) { return a.x!=b.x; }
static inline bool ms_mk_lit_source(int variable,bool sign,MsLit *out)
{
    if(variable<INT_MIN/2||variable>INT_MAX/2)return false;
    out->x=variable+variable+(int)sign;return true;
}
static inline MsLbool ms_lbool_default(void) { MsLbool out={0};return out; }
static inline MsLbool ms_lbool_from_byte(uint8_t value) { MsLbool out={value};return out; }
static inline MsLbool ms_lbool_from_int(int value) { return ms_lbool_from_byte((uint8_t)value); }
static inline int ms_lbool_to_int(MsLbool value) { return value.value; }
static inline bool ms_lbool_not_equal(MsLbool a,MsLbool b) { return !ms_lbool_equal(a,b); }
/* Preserve source uint8 selector truncation even outside the solver's 0..3
 * invariant; reject precisely the source undefined oversized-shift domain. */
static inline bool ms_lbool_and_source(MsLbool a,MsLbool b,MsLbool *out)
{
    uint8_t selector=(uint8_t)((a.value<<1)|(b.value<<3));
    if(selector>=32)return false;out->value=(uint8_t)((UINT32_C(0xF7F755F4)>>selector)&3u);return true;
}
static inline bool ms_lbool_or_source(MsLbool a,MsLbool b,MsLbool *out)
{
    uint8_t selector=(uint8_t)((a.value<<1)|(b.value<<3));
    if(selector>=32)return false;out->value=(uint8_t)((UINT32_C(0xFCFCF400)>>selector)&3u);return true;
}
typedef struct MsIntRange { int begin,end; } MsIntRange;
typedef struct MsInt64Range { int64_t begin,end; } MsInt64Range;
typedef struct MsDoubleRange { double begin,end; bool begin_inclusive,end_inclusive; } MsDoubleRange;
static inline MsIntRange ms_int_range(int begin,int end) { MsIntRange out={begin,end};return out; }
static inline MsInt64Range ms_int64_range(int64_t begin,int64_t end) { MsInt64Range out={begin,end};return out; }
static inline MsDoubleRange ms_double_range(double begin,bool binc,double end,bool einc)
{
    MsDoubleRange out={begin,end,binc,einc};return out;
}
static inline MsBuffer *ms_options_list(MsOptions *registry) { return &registry->entries; }
static inline const char **ms_options_usage_ref(MsOptions *registry) { return &registry->usage; }
static inline const char **ms_options_prefix_ref(MsOptions *registry) { return &registry->help_prefix; }
static inline void ms_set_usage(MsOptions *registry,const char *text) { registry->usage=text; }
static inline void ms_set_help_prefix(MsOptions *registry,const char *text) { registry->help_prefix=text; }
static inline const char *ms_option_type_name(const MsOption *option)
{
    switch(option->type) {
    case MS_OPT_BOOL:return "<bool>";case MS_OPT_INT32:return "<int32>";
    case MS_OPT_INT64:return "<int64>";case MS_OPT_DOUBLE:return "<double>";
    case MS_OPT_STRING:return "<string>";
    }
    return "";
}
static inline bool ms_option_less(const MsOption *left,const MsOption *right)
{
    int category=strcmp(left->category,right->category);
    return category<0||(category==0&&strcmp(ms_option_type_name(left),ms_option_type_name(right))<0);
}
static inline double ms_option_double_get(const MsOption *option) { return option->real; }
static inline double *ms_option_double_ref(MsOption *option) { return &option->real; }
static inline MsOption *ms_option_double_set(MsOption *option,double value) { option->real=value;return option; }
static inline int32_t ms_option_int_get(const MsOption *option) { return option->integer; }
static inline int32_t *ms_option_int_ref(MsOption *option) { return &option->integer; }
static inline MsOption *ms_option_int_set(MsOption *option,int32_t value) { option->integer=value;return option; }
static inline int64_t ms_option_int64_get(const MsOption *option) { return option->integer64; }
static inline int64_t *ms_option_int64_ref(MsOption *option) { return &option->integer64; }
static inline MsOption *ms_option_int64_set(MsOption *option,int64_t value) { option->integer64=value;return option; }
static inline const char *ms_option_string_get(const MsOption *option) { return option->string; }
static inline const char **ms_option_string_ref(MsOption *option) { return &option->string; }
static inline MsOption *ms_option_string_set(MsOption *option,const char *value) { option->string=value;return option; }
static inline bool ms_option_bool_get(const MsOption *option) { return option->boolean; }
static inline bool *ms_option_bool_ref(MsOption *option) { return &option->boolean; }
static inline MsOption *ms_option_bool_set(MsOption *option,bool value) { option->boolean=value;return option; }
static inline size_t ms_input_position(const MsInput *input) { return input->position; }
static inline bool ms_stream_is_eof(const MsInput *input) { return ms_input_peek(input)==EOF; }
static inline bool ms_string_is_eof(const char *input) { return *input=='\0'; }
static inline bool ms_vec_copy_source(const MsIntVec *from,MsIntVec *to)
{
    if(from==to){ms_vec_clear(to,false);return true;}return ms_vec_copy(from,to);
}
static inline void ms_vec_move_source(MsIntVec *from,MsIntVec *to)
{
    if(from==to)ms_vec_clear(to,true);else ms_vec_move(from,to);
}
#endif
