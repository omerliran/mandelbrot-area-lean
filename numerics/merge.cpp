// Merge rigorous rows from the arbitrary-precision and short-integer checkers.
// The input files come from the checkers. Each retained center lies in a
// box [x-1,x+2] by [y-1,y+2] in units 2^-34. Sort one period at a time.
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
void read(const string &path, bool fast) {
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
    if (fast) {
      S a, b;
      if (!(f >> a >> b >> area >> k) || k < 35 || k > 60)
        throw std::runtime_error("short row");
      // C++20 arithmetic shift rounds signed values towards negative infinity.
      x = a >> 26;
      y = b >> 26;
    } else {
      mpz_class a, b;
      if (!(f >> a >> b >> area >> k >> prec) || k < 1 || k > 64 || prec < 192)
        throw std::runtime_error("full row");
      a >>= 46;
      b >>= 46;
      if (!a.fits_slong_p() || !b.fits_slong_p())
        throw std::runtime_error("position range");
      x = a.get_si();
      y = b.get_si();
    }
    if (x < -(S(3) << 34) || x > S(3) << 34 || y < 0 || y > S(3) << 34)
      throw std::runtime_error("coordinates");
    groups[p].push_back({x, y, weight(area)});
    ++count;
  }
  if (!f.eof() || !count)
    throw std::runtime_error("invalid input");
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
int main(int argc, char **argv) {
  try {
    std::ios::sync_with_stdio(false);
    bool fast = false;
    for (int i = 1; i < argc; i++) {
      string path = argv[i];
      if (path == "--short")
        fast = true;
      else if (path == "--full")
        fast = false;
      else
        read(path, fast);
    }
    if (groups.empty())
      throw std::runtime_error("need files");
    Total sum;
    for (auto &item : groups) {
      auto t = combine(item.second);
      std::cout << item.first << " " << t.representatives << " " << t.count
                << " " << t.duplicates << " " << out(t.t) << "\n";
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
