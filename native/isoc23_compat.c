/* glibc 2.38 introduced __isoc23_* entry points for C23 conformance, and the
 * prebuilt cvc5 static archives lean-cvc5 downloads were built against one.
 * panther_base_service is Ubuntu 20.04 (glibc 2.31), which does not export
 * them, so linking panther_veil_minip fails on exactly two undefined symbols:
 * __isoc23_fscanf, referenced by CaDiCaL's resident-set-size probe, and
 * __isoc23_strtol, referenced by cvc5's Minisat::IntOption::parse.
 *
 * The C23 variants differ from the classic ones only in accepting 0b binary
 * literals. One call site reads decimal fields out of /proc and the other
 * parses decimal command-line options, so forwarding is exact rather than
 * approximate.
 *
 * stdlib.h is the portability probe: it defines __GLIBC__ on glibc and exists
 * everywhere, unlike features.h. On macOS, musl, or glibc >= 2.38 this file is
 * an empty translation unit.
 */

#include <stdlib.h>

#if defined(__GLIBC__) && __GLIBC__ == 2 && __GLIBC_MINOR__ < 38

#include <stdarg.h>
#include <stdio.h>

long __isoc23_strtol(const char *nptr, char **endptr, int base) {
  return strtol(nptr, endptr, base);
}

int __isoc23_fscanf(FILE *stream, const char *format, ...) {
  va_list args;
  va_start(args, format);
  int result = vfscanf(stream, format, args);
  va_end(args);
  return result;
}

#endif
