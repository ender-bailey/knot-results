// Search from both ends for Reidemeister moves joining two knot diagrams.
// usage: movepath A B maxcrossings seconds. A and B are PD codes as flat lists of
// numbers. B = "-" means the round unknot. Prints both half paths as JSON, or null.
// The move rules are those of applyMove in KnotCert/Diagram.lean. A move with up = 1
// is the reverse: applying it to the new diagram gives the old one back.
#include <bits/stdc++.h>
using namespace std; typedef vector<array<int,4>> D;
struct Mv{int up=0,k=0,a[6]={0};};           // k=1,2,3; up: apply(mv,new)=old
static array<int,4> rot(const array<int,4>&c,int r){return {c[r%4],c[(r+1)%4],c[(r+2)%4],c[(r+3)%4]};}
static void ren(D&d,int f,int t){for(auto&c:d)for(int&x:c)if(x==f)x=t;}
bool apply(const D&d,const Mv&m,D&o){
 const int*a=m.a;
 if(m.k==1){auto c=rot(d[a[0]],a[1]);if(c[0]!=c[1])return 0;o=d;o.erase(o.begin()+a[0]);if(c[2]==c[3])return o.empty();ren(o,c[3],c[2]);return 1;}
 if(m.k==2){int i=a[0],j=a[2];if(i==j)return 0;auto c=rot(d[i],a[1]),e=rot(d[j],a[3]);if(c[0]!=e[1]||c[1]!=e[0]||a[1]%2==a[3]%2)return 0;
  int p1=c[2],q1=c[3],q2=e[2],p2=e[3];if(p1==p2)return 0;o=d;o.erase(o.begin()+max(i,j));o.erase(o.begin()+min(i,j));
  ren(o,p2,p1);if(q1==p2)q1=p1;if(q2==p2)q2=p1;if(q1==q2)return o.empty();ren(o,q2,q1);return 1;}
 int i=a[0],j=a[2],k=a[4];if(i==j||j==k||i==k)return 0;auto A=rot(d[i],a[1]),B=rot(d[j],a[3]),C=rot(d[k],a[5]);
 if(A[1]!=B[0]||B[1]!=C[0]||C[1]!=A[0])return 0;if(a[1]%2==a[3]%2&&a[3]%2==a[5]%2)return 0;
 int x=A[0],y=A[1],z=B[1],xA=A[2],yA=A[3],yB=B[2],zB=B[3],zC=C[2],xC=C[3];
 auto put=[&](int q,int r,array<int,4>v){for(int s=0;s<4;s++)o[q][(r+s)%4]=v[s];};
 o=d;put(i,a[1],{xC,yB,x,y});put(j,a[3],{yA,zC,y,z});put(k,a[5],{zB,xA,z,x});return 1;}
struct Adj{int n;vector<int>o;Adj(const D&d){n=d.size();o.assign(4*n,-1);unordered_map<int,int>f;for(int i=0;i<4*n;i++){int l=d[i/4][i%4];auto it=f.find(l);if(it==f.end())f[l]=i;else{o[i]=it->second;o[it->second]=i;}}}};
int faces(const Adj&a,vector<int>&id){id.assign(4*a.n,-1);int f=0;for(int s=0;s<4*a.n;s++)if(id[s]<0){int x=s;while(id[x]<0){id[x]=f;int y=x/4*4+(x+1)%4;x=a.o[y];}f++;}return f;} // corner x=(x,x+1)
string canon(const D&d){int n=d.size();if(!n)return"";Adj a(d);string best;vector<int>num(n),r(n),q;for(int s=0;s<n;s++)for(int t=0;t<4;t+=2){
 fill(num.begin(),num.end(),-1);q.clear();num[s]=0;r[s]=t;q.push_back(s);string z;bool worse=0;int st=best.empty()?-1:0;
 for(int h=0;h<(int)q.size()&&!worse;h++){int c=q[h];for(int p=0;p<4;p++){int y=a.o[4*c+(r[c]+p)%4],e=y/4;int pt=y%4;if(num[e]<0){num[e]=q.size();r[e]=pt&2;q.push_back(e);}
  char ch=char(num[e]*4+((pt-r[e]+4)&3));z.push_back(ch);if(st==0){unsigned char b=best[z.size()-1],w=ch;if(w>b){worse=1;break;}if(w<b)st=-1;}}}
 if(!worse&&st==-1)best=z;}return best;}
int U;mt19937 rng(1);
void nbrs(const D&d,vector<pair<Mv,D>>&out){out.clear();int n=d.size();Adj a(d);D o;
 for(int i=0;i<n;i++)for(int r=0;r<4;r++){Mv m;m.k=1;m.a[0]=i;m.a[1]=r;if(apply(d,m,o)){out.push_back({m,o});}
  int y=a.o[4*i+(r+1)%4],j=y/4,s=y%4;m.k=2;m.a[2]=j;m.a[3]=s;if(i<j&&apply(d,m,o))out.push_back({m,o});
  m.k=3;int w=a.o[4*j+(s+1)%4];m.a[4]=w/4;m.a[5]=w%4;if(i<j&&i<w/4&&apply(d,m,o))out.push_back({m,o});}
 if(n+2<=U){vector<int>id;int f=faces(a,id);int L=0;for(auto&c:d)for(int x:c)L=max(L,x);
  // corner c starts edge at slot c; edges on a face = slots whose corner id is the face
  vector<vector<int>>F(f);for(int c=0;c<4*n;c++)F[id[c]].push_back(c);
  for(auto&v:F)for(size_t p=0;p<v.size();p++)for(size_t q=p+1;q<v.size();q++){int e=v[p],g=v[q];int le=d[e/4][e%4],lg=d[g/4][g%4];if(le==lg)continue;
   for(int ov=0;ov<2;ov++){D x=d;int nx=L+1,ny=L+2,nf=L+3,nh=L+4;x[e/4][e%4]=nf;int hs=a.o[g];x[hs/4][hs%4]=nh;
    array<int,4>c={nx,ny,le,lg},b={ny,nx,nh,nf};int r1=ov,r2=1-ov;array<int,4>C,B;for(int s=0;s<4;s++){C[(r1+s)%4]=c[s];B[(r2+s)%4]=b[s];}
    x.push_back(C);x.push_back(B);Adj z(x);vector<int>t;if(faces(z,t)!=n+4){fprintf(stderr,"genus!");exit(3);}Mv m;m.up=1;m.k=2;m.a[0]=n;m.a[1]=r1;m.a[2]=n+1;m.a[3]=r2;D back;if(!apply(x,m,back)||back!=d)continue;out.push_back({m,x});}}}
}
struct S{D d;int par;Mv m;int side;};
D rd(const char*s){D d;stringstream z(s);int a,b,c,e;while(z>>a>>b>>c>>e)d.push_back({a,b,c,e});return d;}
void pd(const D&d){printf("[");for(size_t i=0;i<d.size();i++)printf("%s[%d,%d,%d,%d]",i?",":"",d[i][0],d[i][1],d[i][2],d[i][3]);printf("]");}
#ifndef MOVEWALK
int main(int c,char**v){D A=rd(v[1]);bool two=v[2][0]!='-';U=atoi(v[3]);double lim=atof(v[4]);const int T=0;const size_t cap=6000000;
 vector<S>st;unordered_map<string,int>seen[2];typedef array<int,3>K;priority_queue<K,vector<K>,greater<K>>pq[2];
 auto add=[&](D d,int p,Mv m,int s)->int{string k=canon(d);if(seen[s].count(k))return -1;int id=st.size();seen[s][k]=id;st.push_back({d,p,m,s});pq[s].push({(int)d.size(),id,id});if(two){auto it=seen[1-s].find(k);if(it!=seen[1-s].end())return it->second+(1<<30)*0,id|(1<<30);}else if((int)d.size()<=T)return id|(1<<30);return -1;};
 int hit=-1;add(A,-1,Mv(),0);if(two){int h=add(rd(v[2]),-1,Mv(),1);if(h>=0)hit=h&~(1<<30);}else if((int)A.size()<=T)hit=0;
 auto t0=chrono::steady_clock::now();vector<pair<Mv,D>>nb;long it=0;
 while(hit<0&&st.size()<cap){int s=two?it&1:0;it++;if(pq[s].empty()){s=1-s;if(!two||pq[s].empty())break;}
  if(it%256==0&&chrono::duration<double>(chrono::steady_clock::now()-t0).count()>lim)break;
  int id=pq[s].top()[2];pq[s].pop();nbrs(st[id].d,nb);for(auto&x:nb){int h=add(x.second,id,x.first,s);if(h>=0){hit=h&~(1<<30);break;}}}
 fprintf(stderr,"states %zu left %zu %zu\n",st.size(),pq[0].size(),pq[1].size());
 if(hit<0){int m=99;for(auto&s:st)m=min(m,(int)s.d.size());printf("null\n");fprintf(stderr,"min %d\n",m);return 1;}
 auto dump=[&](int id){vector<int>p;for(;id>=0;id=st[id].par)p.push_back(id);reverse(p.begin(),p.end());printf("[");for(size_t i=0;i<p.size();i++){auto&s=st[p[i]];printf("%s{\"up\":%d,\"k\":%d,\"a\":[%d,%d,%d,%d,%d,%d],\"d\":",i?",":"",s.m.up,s.m.k,s.m.a[0],s.m.a[1],s.m.a[2],s.m.a[3],s.m.a[4],s.m.a[5]);pd(s.d);printf("}");}printf("]");};
 int f=hit,b=-1;if(two){string k=canon(st[hit].d);f=seen[0][k];b=seen[1][k];}
 printf("{\"f\":");dump(f);printf(",\"b\":");if(two)dump(b);else printf("null");printf("}\n");}
#endif
