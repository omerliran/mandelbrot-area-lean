#pragma once

#include <cmath>
#include <cstdlib>
#include <istream>
#include <string>

// Decimal guesses are untrusted. A tiny coordinate can round to a
// subnormal or zero before conversion to the Q60 midpoint. Some
// iostreams report such an underflow as a failed extraction. Accept
// finite rounded values, checking the entire token in every case.
inline bool proposal_value(std::istream &in, double &value) {
  std::string token;
  if (!(in >> token))
    return false;
  char *end = nullptr;
  value = std::strtod(token.c_str(), &end);
  return end != token.c_str() && end == token.c_str() + token.size() &&
         std::isfinite(value);
}
