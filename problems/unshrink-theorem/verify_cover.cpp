// Independent verifier for a three-packet partition certificate.
// Build with g++ -O3 -std=c++17 verify_cover.cpp -o verify_cover
// Run verify_cover [certificate-directory [m]]; by default verify all ten layers.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;
constexpr int floor_value = 78;
constexpr int max_value = 148; // 2*36 + 76
using Triple = std::array<int, 3>;
using PacketIds = std::array<std::size_t, 3>;

static Word parse_mask(const std::string& s) {
    if (s.empty() || s.size() > 16 ||
        s.find_first_not_of("0123456789abcdefABCDEF") != std::string::npos)
        throw std::runtime_error("bad hexadecimal packet mask: " + s);
    return std::stoull(s, nullptr, 16);
}

struct Packet {
    int total;
    std::vector<char> reaches;
};

static Packet check_packet(Word mask, int m, int upper,
                           const std::vector<std::vector<Triple>>& triples) {
    int total = 0;
    std::array<std::bitset<max_value + 1>, max_value + 1> dp{};
    dp[0].set(0);
    for (int i = 0; i < m; ++i) {
        if (!(mask & (Word{1} << i))) continue;
        const int w = 2 * i + 1;
        total += w;
        // dp[x][y] is true if the assigned weights yield x,y in the first
        // two parts. Descending x keeps dp[x-w] from the previous step.
        for (int x = std::min(total, upper); x >= 0; --x) {
            dp[x] |= dp[x] << w;
            if (x >= w) dp[x] |= dp[x - w];
        }
    }
    if (total < 3 * floor_value || total > 3 * upper)
        throw std::runtime_error("packet sum outside the admissible range");
    Packet packet{total, {}};
    for (const auto& t : triples[total])
        packet.reaches.push_back(dp[t[0]].test(t[1]));
    return packet;
}

static Word count_profiles(int m, int upper) {
    // Multiplicity generating function in the number of coordinates and total.
    const int total = m * m;
    std::vector<std::vector<Word>> ways(10, std::vector<Word>(total + 1));
    ways[0][0] = 1;
    for (int v = floor_value; v <= upper; ++v)
        for (int n = 1; n <= 9; ++n)
            for (int s = v; s <= total; ++s)
                ways[n][s] += ways[n - 1][s - v];
    return ways[9][total];
}

static void verify_layer(const std::string& dir, int m) {
    const int upper = 2 * m + 76;
    const Word full = (Word{1} << m) - 1;
    std::vector<std::vector<Triple>> triples(3 * upper + 1);
    for (int a = floor_value; a <= upper; ++a)
        for (int b = a; b <= upper; ++b)
            for (int c = b; c <= upper; ++c)
                triples[a+b+c].push_back({a, b, c});

    const std::string path = dir + "/cover-" + std::to_string(m) + ".txt";
    std::ifstream input(path);
    if (!input) throw std::runtime_error("cannot open " + path);
    std::unordered_map<Word, std::size_t> ids;
    std::vector<Packet> packets;
    auto get_id = [&](Word mask) {
        auto inserted = ids.emplace(mask, packets.size());
        if (inserted.second) packets.push_back(check_packet(mask, m, upper, triples));
        return inserted.first->second;
    };
    std::map<std::pair<int, int>, std::vector<PacketIds>> classes;
    std::string line;
    std::size_t rows = 0;
    while (std::getline(input, line)) {
        ++rows;
        std::istringstream tokens(line);
        std::string first, second, extra;
        if (!(tokens >> first >> second) || (tokens >> extra))
            throw std::runtime_error("two packet masks required at row " + std::to_string(rows));
        const Word a = parse_mask(first), b = parse_mask(second);
        if (!a || !b || (a & b) || ((a | b) & ~full) || (a | b) == full)
            throw std::runtime_error("invalid packet partition at row " + std::to_string(rows));
        PacketIds row{get_id(a), get_id(b), get_id(full ^ (a | b))};
        int s = packets[row[0]].total, t = packets[row[1]].total;
        if (s > t || t > packets[row[2]].total)
            throw std::runtime_error("packet sums out of order at row " + std::to_string(rows));
        classes[{s, t}].push_back(row);
    }
    if (input.bad() || rows == 0) throw std::runtime_error("unreadable or empty " + path);

    // first_at[S][v] starts the triples of sum S whose first value is >= v.
    std::vector<std::vector<int>> first_at(3 * upper + 1, std::vector<int>(upper + 1));
    for (int s = 3 * floor_value; s <= 3 * upper; ++s) {
        const auto& list = triples[s];
        int idx = 0;
        for (int v = floor_value; v <= upper; ++v) {
            while (idx < static_cast<int>(list.size()) && list[idx][0] < v) ++idx;
            first_at[s][v] = idx;
        }
    }
    Word checked = 0;
    const std::vector<PacketIds> empty;
    for (int s = 3 * floor_value; 3 * s <= m * m; ++s) {
        for (int t = s; s + 2 * t <= m * m; ++t) {
            int u = m * m - s - t;
            if (u > 3 * upper) continue;
            auto found = classes.find({s,t});
            const auto& candidates = found == classes.end() ? empty : found->second;
            const std::size_t words = (candidates.size() + 63) / 64;
            std::array<int, 3> totals{s,t,u};
            std::array<std::vector<Word>, 3> matches;
            for (int pos = 0; pos < 3; ++pos) {
                matches[pos].resize(triples[totals[pos]].size() * words);
                for (std::size_t r = 0; r < candidates.size(); ++r) {
                    const auto& reaches = packets[candidates[r][pos]].reaches;
                    for (std::size_t j = 0; j < reaches.size(); ++j)
                        if (reaches[j]) matches[pos][j * words + r / 64] |= Word{1} << (r % 64);
                }
            }
            for (std::size_t i = 0; i < triples[s].size(); ++i) {
                for (std::size_t j = first_at[t][triples[s][i][2]]; j < triples[t].size(); ++j) {
                    const std::size_t first = first_at[u][triples[t][j][2]];
                    for (std::size_t k = first; k < triples[u].size(); ++k) {
                        bool ok = false;
                        for (std::size_t w = 0; w < words; ++w) {
                            if (matches[0][i*words+w] & matches[1][j*words+w] & matches[2][k*words+w]) {
                                ok = true;
                                break;
                            }
                        }
                        if (!ok) {
                            std::ostringstream error;
                            error << "uncovered m=" << m;
                            for (const auto& group : {triples[s][i], triples[t][j], triples[u][k]})
                                for (int value : group) error << ' ' << value;
                            throw std::runtime_error(error.str());
                        }
                        ++checked;
                    }
                }
            }
        }
    }
    if (!checked || checked != count_profiles(m, upper))
        throw std::runtime_error("enumeration count disagrees with the generating function");
    std::cout << "m=" << m << " rows=" << rows << " packets=" << packets.size()
              << " checked=" << checked << std::endl;
}

int main(int argc, char** argv) {
    try {
        if (argc > 3) throw std::runtime_error("usage: verify_cover [directory [m]]");
        const std::string dir = argc >= 2 ? argv[1] : ".";
        int first = 27, last = 36;
        if (argc == 3) first = last = std::stoi(argv[2]);
        if (first < 27 || first > 36) throw std::runtime_error("m must be in 27..36");
        for (int m = first; m <= last; ++m) verify_layer(dir, m);
        return 0;
    } catch (const std::exception& failure) {
        std::cerr << failure.what() << std::endl;
        return 1;
    }
}
