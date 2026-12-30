// Independent CMP enclosure, GMP integers only. Input rows are m,N,shift.
// No old sign table, continued fraction, Riccati equation or matrix LDL.
#include <gmpxx.h>
#include <algorithm>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Z = mpz_class;
void require(bool ok,const char* what){if(!ok)throw runtime_error(what);}
struct Retry {};
static thread_local int P;
static thread_local Z S;
struct Ball {
  Z m,r;  // [m-r,m+r] * 2^(-P)
  Ball():m(0),r(0){}
  Ball(Z v,Z u):m(std::move(v)),r(std::move(u)){require(r>=0,"negative radius");}
  Ball operator+(const Ball& b) const {return {m+b.m,r+b.r};}
  Ball operator-(const Ball& b) const {return {m-b.m,r+b.r};}
  Ball operator*(const Ball& b) const {
    Z t=m*b.m,e=abs(m)*b.r+abs(b.m)*r+r*b.r;
    return {t>>P,(e>>P)+2};
  }
  Ball times(long h) const {return {m*h,r*(h<0?-h:h)};}
  Ball scale(const Z& u,const Z& v) const {
    require(v>0,"denominator");
    // GMP / rounds toward zero. Both discarded parts are covered by two units.
    return {m*u/v,r*abs(u)/v+2};
  }
  Ball reciprocal() const {
    if(abs(m)<=r)throw Retry();
    Z e=(S*S*r)/(abs(m)*(abs(m)-r));
    return {(S*S)/m,e+2};
  }
  char sign()const{
    if(abs(m)<=r) throw Retry();
    return m>0?'+':'-';
  }
};
// Entire normalized spherical Bessel function F_j. X/Y=x^2.
Ball series(int j,const Z& X,const Z& Y){
  Ball v(S,0),s=v;
  for(long i=1;i<100000;i++){
    Z den=Y*(2*i)*(2*j+2*i+1);
    v=v.scale(-X,den);
    // Omitted alternating tail starts at v and successive ratios decrease.
    if(den>X && abs(v.m)+v.r<=16) return {s.m,s.r+abs(v.m)+v.r};
    s=s+v;
  }
  throw runtime_error("series did not converge");
}
// Taylor coefficients of F_j(x/(1-z)), satisfying
// (1-z)^4 v'' + 2 j (1-z)^3 v' + x^2 v=0.
vector<Ball> jet(int j,int n,const vector<Ball>& f,const Z& X,const Z& Y){
  vector<Ball> v(n+1);v[0]=f[j];v[1]=f[j+1].scale(-X,Y*(2*j+3));
  const int c[5]={1,-4,6,-4,1},d[4]={1,-3,3,-1};
  for(int i=0;i+2<=n;i++){
    Ball t=v[i].scale(X,Y);
    for(int l=1;l<=min(i,4);l++)
      t=t+v[i-l+2].times(c[l]*(i-l+2)*(i-l+1));
    for(int l=0;l<=min(i,3);l++)t=t+v[i-l+1].times(2*j*d[l]*(i-l+1));
    v[i+2]=t.scale(-1,(i+1)*(i+2));
  }
  return v;
}
// Form C(z)=F_(a+1)(x/(1-z)) / ((1-z) F_a(x/(1-z))).
vector<Ball> moments(int a,int b,const vector<Ball>& f,const Z& X,const Z& Y){
  auto v=jet(a,2*b,f,X,Y);auto w=jet(a+1,2*b,f,X,Y);
  for(int i=2*b;i>0;i--)v[i]=v[i]-v[i-1];
  auto inv=v[0].reciprocal();
  for(int i=0;i<=2*b;i++){
    Ball s=w[i];for(int j=1;j<=i;j++)s=s-v[j]*w[i-j];
    w[i]=s*inv;
  }
  return vector<Ball>(w.begin()+2,w.end());
}
// Signed moments of monic orthogonal polynomials. No dense matrix elimination.
string signature(vector<Ball> g,int b){
  vector<Ball> last(g.size());
  Ball previous_ratio,previous_inverse;
  string sig;
  for(int j=0;j<b;j++){
    sig+=g[j].sign();
    if(j==b-1)break;
    Ball inv=g[j].reciprocal(),ratio=g[j+1]*inv;
    Ball alpha=ratio-previous_ratio,beta=g[j]*previous_inverse;
    vector<Ball> h(g.size()-1);
    for(int i=j+1;i<int(h.size());i++)h[i]=g[i+1]-alpha*g[i]-beta*last[i];
    last=std::move(g);g=std::move(h);previous_ratio=ratio;previous_inverse=inv;
  }
  return sig;
}
struct Job {int m,shift; Z N;};
string solve(const Job& job,int step,int bits){
  P=bits;S=Z(1)<<P;
  int m=job.m; Z n=job.N+step,den=Z(1)<<job.shift;
  Z X=n*n,Y=den*den;
  // J_{M+1} positive-tail test by row sum: x < M.
  int M=int(mpz_class(n/den).get_si())+1;
  require(M>m && M<3*m+10 && M*den>n,"tail");
  vector<Ball> f(M+2);
  for(int j=m-m/2;j<=M+1;j++)f[j]=series(j,X,Y);
  for(int j=m+1;j<=M+1;j++)require(f[j].sign()=='+',"upper sign");
  require(f[m].sign()=='-',"pure crossing");
  ostringstream out;
  for(int b=1;b<=m/2;b++){
    int a=m-b;
    string jac;
    for(int k=a+1;k<=m+1;k++)jac+=(f[k].sign()==f[k-1].sign()?'+':'-');
    auto sig=signature(moments(a,b,f,X,Y),b);
    require(count(jac.begin(),jac.end(),'-')==count(sig.begin(),sig.end(),'-'),"INDEX MISMATCH");
    out<<m<<','<<b<<','<<n<<','<<job.shift<<','<<P<<','<<M<<','<<jac<<','<<sig<<'\n';
  }
  return out.str();
}
int main(int argc,char**argv){
  int step=argc>1?stoi(argv[1]):0;
  vector<Job> jobs;string line;
  while(getline(cin,line)){
    replace(line.begin(),line.end(),',',' ');istringstream stream(line);Job j;
    require(bool(stream>>j.m>>j.N>>j.shift),"bad row");
    require(j.m>=2&&j.m<=250&&j.shift==28&&j.N>0,"bad inputs");jobs.push_back(j);
  }
  require(!jobs.empty(),"no jobs");
  vector<string> out(jobs.size()),err(jobs.size());
#pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<jobs.size();i++){
    try{
      for(int p=std::max(256,12*jobs[i].m);p<=32768;p*=2){
        try{out[i]=solve(jobs[i],step,p);break;}catch(const Retry&){}
      }
      if(out[i].empty())err[i]="precision exhausted";
    }catch(const exception&e){err[i]=e.what();}
  }
  for(size_t i=0;i<jobs.size();i++)if(!err[i].empty()){
    cerr<<jobs[i].m<<": "<<err[i]<<endl;return 1;
  }
  cout<<"m,b,N,shift,P,M,jacobi,orthogonal\n";
  for(auto&s:out)cout<<s;
}
