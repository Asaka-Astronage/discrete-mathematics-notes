// Text DIMACS and LRAT. The only acceptance condition is a checked empty addition.
#include <algorithm>
#include <charconv>
#include <climits>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Clause = vector<int>;

void require(bool ok, const char *why) { if (!ok) throw runtime_error(why); }
int number(const string &s) {
    int n;
    auto r = from_chars(s.data(), s.data()+s.size(), n);
    require(r.ec == errc{} && r.ptr == s.data()+s.size() && n != INT_MIN, "invalid integer");
    return n;
}
struct Checker {
    map<int, Clause> db;
    vector<signed char> values{0};
    Clause trail;
    int last = 0;
    bool empty = false;

    void literal(int l) {
        size_t v = abs(l);
        if (values.size() <= v) values.resize(v+1);
    }
    bool assign(int l) {
        auto &val = values[abs(l)];
        if (val) return val == (l>0 ? 1 : -1);
        val = l>0 ? 1 : -1;
        trail.push_back(abs(l));
        return true;
    }
    void undo(size_t mark) {
        while (trail.size()>mark) { values[trail.back()]=0; trail.pop_back(); }
    }
    // Consume exactly the listed unit steps up to the first negative hint.
    bool propagate(const Clause &h, size_t &i, bool conflict) {
        while (i<h.size() && h[i]>0) {
            require(!conflict,"hint after conflict");
            int unit = 0;
            for (int l : db.at(h[i++])) {
                int val = (l>0 ? 1 : -1)*values[abs(l)];
                require(val<=0,"satisfied hint");
                if (!val) {
                    require(!unit || unit==l,"nonunit hint");
                    unit=l;
                }
            }
            if (unit) assign(unit);
            else conflict=true;
        }
        return conflict;
    }
    void add(int id, const Clause &c, const Clause &h) {
        require(id>last,"addition ID out of order");
        bool conflict=false;
        for (int l:c) { literal(l); if (!assign(-l)) conflict=true; }
        size_t i=0;
        conflict=propagate(h,i,conflict);
        if (!conflict) {
            require(!c.empty(),"empty clause without RUP conflict");
            int pivot=c.front();
            for (auto &[j,d]:db) {
                if (find(d.begin(),d.end(),-pivot)==d.end()) continue;
                require(i<h.size() && h[i++]==-j,"missing or unordered RAT candidate");
                size_t mark=trail.size();
                bool blocked=false;
                for (int l:d) if (l != -pivot && !assign(-l)) blocked=true;
                require(propagate(h,i,blocked),"unproved RAT resolvent");
                undo(mark);
            }
        }
        require(i==h.size(),"unused hints");
        undo(0);
        db.emplace(id,c);
        last=id;
        empty |= c.empty();
    }
    void input(istream &f) {
        int vars=-1, count=-1;
        string line,token;
        Clause c;
        while (getline(f,line)) {
            istringstream s(line);
            if (!(s>>token) || token=="c") continue;
            if (vars<0) {
                require(token=="p" && (s>>token) && token=="cnf" && (s>>vars>>count)
                    && vars>=0 && count>=0 && !(s>>token),"invalid DIMACS header");
                continue;
            }
            do {
                int l=number(token);
                require(abs(l)<=vars,"literal outside header");
                if (l) { literal(l); c.push_back(l); }
                else { require(last<count,"extra input clause"); db[++last].swap(c); }
            } while (s>>token);
        }
        require(f.eof() && c.empty() && last==count,"incomplete DIMACS");
    }
    void proof(istream &f) {
        string line,t;
        while (getline(f,line)) {
            istringstream s(line);
            if (!(s>>t) || t=="c") continue;
            int id=number(t);
            require(bool(s>>t),"missing LRAT body");
            bool del=t=="d";
            auto list=[&](bool first) {
                Clause v;
                while (true) {
                    if (!first) require(bool(s>>t),"unterminated LRAT list");
                    first=false;
                    int n=number(t);
                    if (!n) return v;
                    v.push_back(n);
                }
            };
            Clause c=list(!del);
            if (del) {
                require(id>=last,"deletion ID out of order");
                for (int j:c) require(db.erase(j)==1,"deleting absent clause");
                last=id;
            } else add(id,c,list(false));
            require(!(s>>t),"trailing tokens");
        }
        require(f.eof() && empty,"no checked empty clause");
    }
};
int main(int argc, char **argv) {
    try {
        require(argc==3,"usage: verify_lrat input.cnf proof.lrat");
        ifstream f(argv[1]),p(argv[2]);
        require(f.good() && p.good(),"cannot open input");
        Checker c;
        c.input(f); c.proof(p);
        cout<<"PASS\n";
    } catch (const exception &e) { cerr<<"REJECT: "<<e.what()<<"\n"; return 1; }
}
