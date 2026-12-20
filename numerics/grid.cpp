// Proposal stage only. Sample an adaptive mesh of critical orbits.
// No floating-point test here is used to certify a contribution.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <unordered_set>

using C = std::complex<double>;
using std::norm;
using H = std::uint64_t;
struct Key {
  long long x, y;
  int p;
  bool operator==(const Key &b) const = default;
};
struct Hash {
  std::size_t operator()(const Key &k) const noexcept {
    return H(k.x) * 153248290417ULL + H(k.y) * 129852911ULL +
           H(k.p) * 982471ULL;
  }
};
std::unordered_set<Key, Hash> seen;
double minimum = 0, found = 0;
int period = 0, smallest = 14;
long long attempts = 0, points = 0, additions = 0, steps = 0;
Key key(int p, C a) {
  return {std::llround(a.real() * 1e10),
          std::llround(std::abs(a.imag()) * 1e10), p};
}
inline C advance(C z, C c) {
  return {z.real() * z.real() - z.imag() * z.imag() + c.real(),
          2 * z.real() * z.imag() + c.imag()};
}
inline C propagate(C z, C d) {
  return {2 * (z.real() * d.real() - z.imag() * d.imag()) + 1.,
          2 * (z.real() * d.imag() + z.imag() * d.real())};
}
bool root(int n, C &a, double &area) {
  for (int t = 0; t < 16; t++) {
    C z = a, d = 1., g = 2.;
    double keep = norm(z);
    for (int j = 1; j < n; j++) {
      if (!(norm(z) < 8.))
        return false;
      keep = std::min(keep, norm(z));
      d = propagate(z, d);
      g = 2. * z * g;
      z = advance(z, a);
    }
    if (!(norm(d) > 1e-20))
      return false;
    C q = z / d;
    a -= q;
    if (norm(q) < 4e-30 && norm(z) < .001 * keep) {
      area = std::acos(-1.) / norm(g * d);
      return area > minimum && area < .1 && norm(a) < 5.;
    }
  }
  return false;
}
void seek(C c, C z, C d, int n) {
  if (n < smallest || !(norm(d) > 1e-18))
    return;
  C a = c - z / d;
  if (!(norm(a) < 5.) || seen.contains(key(n, a)))
    return;
  ++attempts;
  double area = 0;
  if (!root(n, a, area))
    return;
  Key k = key(n, a);
  if (!seen.insert(k).second)
    return;
  found += area * (std::abs(a.imag()) > 1e-13 ? 2 : 1);
  ++additions;
  std::printf("%d %.17g %.17g %.17g\n", n, a.real(), std::abs(a.imag()), area);
}
// h is the half-side. Refine cells showing appreciable parameter
// sensitivity, including cells with late escape or near a new minimum.
void visit(C c, double h, int depth) {
  ++points;
  double x = c.real(), y = c.imag(), t = x - .25, w = y * y + t * t;
  if (w * (w + t) - .25 * y * y < -h * 3 * (w + h) || norm(c + 1.) < .0625 - h)
    return;
  C z = c, d = 1.;
  double best = norm(z);
  bool active = false;
  double h2 = h * h;
  int last = 1;
  for (int n = 2; n <= period; n++) {
    d = propagate(z, d);
    z = advance(z, c);
    double v = norm(z);
    double a = norm(d) * h2;
    last = n;
    if (v > 16.) {
      active = active && n >= smallest && v < 64. * a;
      break;
    }
    if (a > 0.001 || v < 64. * a)
      active = true;
    if (v < best) {
      if (n >= smallest && (v < 100. * a || (depth == 0 && v < 1024. * a)))
        seek(c, z, d, n);
      best = v;
    }
    if (v > 0. && n > smallest && a > 4.)
      break;
  }
  steps += last;
  if (!active || depth == 0)
    return;
  h *= .5;
  visit({x - h, y - h}, h, depth - 1);
  visit({x + h, y - h}, h, depth - 1);
  visit({x - h, y + h}, h, depth - 1);
  visit({x + h, y + h}, h, depth - 1);
}
int main(int argc, char **argv) {
  if (argc != 5 && argc != 7)
    return 2;
  int depth = std::atoi(argv[1]);
  period = std::atoi(argv[2]);
  minimum = std::atof(argv[3]);
  smallest = std::atoi(argv[4]);
  int residue = argc > 5 ? std::atoi(argv[5]) : 0,
      parts = argc > 5 ? std::atoi(argv[6]) : 1;
  if (depth < 0 || depth > 16 || period > 2048 || period < smallest ||
      smallest < 2 || !(minimum > 0) || parts > 512 || residue < 0 ||
      residue >= parts)
    return 2;
  char line[512];
  while (std::fgets(line, sizeof line, stdin)) {
    int p;
    double x, y;
    if (std::sscanf(line, "%d%lf%lf", &p, &x, &y) == 3 && p >= 1 &&
        p <= period && std::abs(x) <= 3 && std::abs(y) <= 3)
      seen.insert(key(p, {x, y}));
  }
  double s = 1. / 512;
  for (int j = residue; j < 576; j += parts) {
    for (int i = 0; i < 1280; i++)
      visit({-2. + (i + .5) * s, (j + .5) * s}, .5 * s, depth);
  }
  std::fprintf(stderr,
               "points %lld steps %lld newton %lld new %lld rough area %.12g\n",
               points, steps, attempts, additions, found);
  return std::ferror(stdout) ? 3 : 0;
}
