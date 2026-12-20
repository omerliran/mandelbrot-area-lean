// Merge rigorous rows from the arbitrary-precision and short-integer checkers.
// The input files come from the checkers. Each retained center lies by default
// in a box [x-1,x+2] by [y-1,y+2] in units 2^-34. Sort one period at a time.
#include <algorithm>
#include <cstdint>
#include <deque>
#include <fstream>
#include <gmpxx.h>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>
using S = std::int64_t;
using U = unsigned __int128;
using std::string;
using std::vector;
static_assert(sizeof(long) >= 8);
struct Point {
  S x, y;
  U t;
  bool operator<(const Point &b) const {
    if (x != b.x)
      return x < b.x;
    if (y != b.y)
      return y < b.y;
    return t > b.t;
  }
};
string out(U u) {
  string s;
  do {
    s.push_back(char('0' + u % 10));
    u /= 10;
  } while (u);
  std::reverse(s.begin(), s.end());
  return s;
}
U weight(const string &s) {
  if (s.empty() || s.size() > 38)
    throw std::runtime_error("invalid weight");
  U t = 0;
  for (char c : s) {
    if (c < '0' || c > '9')
      throw std::runtime_error("invalid digits");
    t = 10 * t + U(c - '0');
  }
  if (!t || t > U(1) << 122)
    throw std::runtime_error("weight range");
  return t;
}
struct Total {
  U t = 0;
  std::uint64_t count = 0, representatives = 0, duplicates = 0;
  void add(U w) {
    if (w > (U(1) << 126) - t)
      throw std::runtime_error("overflow");
    t += w;
  }
  void merge(Total q) {
    add(q.t);
    count += q.count;
    representatives += q.representatives;
    duplicates += q.duplicates;
  }
};
std::map<int, vector<Point>> groups;
void read(const string &path, bool fast, bool tight, int group, int batches) {
  std::ifstream f(path);
  if (!f)
    throw std::runtime_error("input missing");
  string area;
  std::uint64_t count = 0;
  int p, k, prec;
  while (f >> p) {
    S x, y;
    if (p < 1 || p > 65536)
      throw std::runtime_error("period range");
    ++count;
    if (p % batches != group) {
      f.ignore(std::numeric_limits<std::streamsize>::max(), '\n');
      continue;
    }
    if (fast) {
      S a, b;
      if (!(f >> a >> b >> area >> k) || k < 35 || k > 60)
        throw std::runtime_error("short row");
      // C++20 arithmetic shift rounds signed values towards negative infinity.
      x = a >> (tight ? 10 : 26);
      y = b >> (tight ? 10 : 26);
    } else {
      mpz_class a, b;
      if (!(f >> a >> b >> area >> k >> prec) || k < 1 || k > 64 || prec < 192)
        throw std::runtime_error("full row");
      a >>= tight ? 30 : 46;
      b >>= tight ? 30 : 46;
      if (!a.fits_slong_p() || !b.fits_slong_p())
        throw std::runtime_error("position range");
      x = a.get_si();
      y = b.get_si();
    }
    const S lim = S(3) << (tight ? 50 : 34);
    if (x < -lim || x > lim || y < 0 || y > lim)
      throw std::runtime_error("coordinates");
    if (tight)
      y = y * 64 + (fast ? std::min(k, 50) : 50);
    groups[p].push_back({x, y, weight(area)});
  }
  if (!f.eof() || !count)
    throw std::runtime_error("invalid input");
  if (group == 0)
    std::cerr << path << " " << count << " rows\n";
}
Total combine(vector<Point> &v) {
  std::sort(v.begin(), v.end());
  std::deque<std::pair<S, S>> queue;
  std::set<S> ys;
  Total total;
  for (const auto &z : v) {
    while (!queue.empty() && queue.front().first <= z.x - 4) {
      if (ys.erase(queue.front().second) != 1)
        throw std::logic_error("window invariant");
      queue.pop_front();
    }
    auto j = ys.lower_bound(z.y - 3);
    if (j != ys.end() && *j <= z.y + 3) {
      ++total.duplicates;
      continue;
    }
    if (!ys.insert(z.y).second)
      throw std::logic_error("duplicate ordinate");
    queue.emplace_back(z.x, z.y);
    ++total.representatives;
    ++total.count;
    total.add(z.t);
    // Since every retained y is nonnegative, the conjugate of a row
    // with y >= 4 lies strictly below all retained positive-side boxes.
    if (z.y >= 4) {
      ++total.count;
      total.add(z.t);
    }
  }
  return total;
}
// A midpoint on the 2^-50 grid loses less than one grid unit per
// coordinate. The low six bits of the stored ordinate hold the
// certified disk exponent, capped at 50. Larger exponents can safely
// use one unit for the disk radius. Every box is closed.
S y_cell(const Point &p) { return p.y >> 6; }
S radius(const Point &p) { return 1 + (S(1) << (50 - (p.y & 63))); }
constexpr S max_radius = 1 + (S(1) << 15);

Total combine_tight(vector<Point> &v) {
  std::sort(v.begin(), v.end());
  Total total;
  std::size_t begin = 0;
  for (std::size_t i = 0; i < v.size(); ++i) {
    const Point &z = v[i];
    const S r = radius(z);
    const S y = y_cell(z);
    while (v[begin].x < z.x - 2 * max_radius)
      ++begin;
    bool keep = true;
    // Compare against all possible overlaps, even if an earlier
    // comparison discarded the competing point. Two intersecting
    // boxes cannot both win the same comparison.
    for (std::size_t j = begin; j < v.size() && v[j].x <= z.x + r + max_radius;
         ++j) {
      if (i == j)
        continue;
      const Point &w = v[j];
      const S s = radius(w);
      if (std::abs(z.x - w.x) > r + s || std::abs(y - y_cell(w)) > r + s)
        continue;
      if (w.t > z.t || (w.t == z.t && (s < r || (s == r && j < i)))) {
        keep = false;
        break;
      }
    }
    if (!keep) {
      ++total.duplicates;
      continue;
    }
    ++total.representatives;
    ++total.count;
    total.add(z.t);
    // Reflection preserves disjointness between different rows:
    // y1 + y2 >= |y1 - y2| for nonnegative y1 and y2. The
    // strict inequality here separates a row from its own reflection.
    if (y > r) {
      ++total.count;
      total.add(z.t);
    }
  }
  return total;
}
int main(int argc, char **argv) {
  try {
    std::ios::sync_with_stdio(false);

    bool tight = argc > 1 && string(argv[1]) == "--tight";
    int start = tight ? 2 : 1;
    int batches = 1;
    if (start < argc && string(argv[start]) == "--batches") {
      if (start + 1 >= argc)
        throw std::runtime_error("missing batch count");
      const string value = argv[start + 1];
      batches = std::stoi(value);
      if (std::to_string(batches) != value || batches < 1 || batches > 128)
        throw std::runtime_error("batch count must be between 1 and 128");
      start += 2;
    }
    // Every period belongs to one pass. Check all rows for that
    // period together and free them before the next pass.
    std::map<int, Total> results;
    for (int group = 0; group < batches; ++group) {
      bool fast = false;
      for (int i = start; i < argc; i++) {
        string path = argv[i];
        if (path == "--short")
          fast = true;
        else if (path == "--full")
          fast = false;
        else
          read(path, fast, tight, group, batches);
      }
      for (auto &item : groups) {
        auto t = tight ? combine_tight(item.second) : combine(item.second);
        if (!results.emplace(item.first, t).second)
          throw std::logic_error("repeated period");
      }
      std::cerr << "Finished batch " << group + 1 << " of " << batches << "\n";
      groups.clear();
    }
    if (results.empty())
      throw std::runtime_error("need files");
    Total sum;
    for (auto &[p, t] : results) {
      std::cout << p << " " << t.representatives << " " << t.count << " "
                << t.duplicates << " " << out(t.t) << "\n";
      sum.merge(t);
    }
    std::cout << "total " << sum.representatives << " " << sum.count << " "
              << sum.duplicates << " " << out(sum.t) << "\n";
    return std::cout ? 0 : 3;
  } catch (const std::exception &e) {
    std::cerr << e.what() << "\n";
    return 1;
  }
}
