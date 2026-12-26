// Does a definite form fit into Z^N next to m vectors of square 2 that share no coordinate? Used by onetheorem.py.
// Input lines: name m r N and the r * r products. Output: name fits|none|? (? = search limit reached).
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<int>> Mat; int k,m0; long cn; bool found; long lim=200000000; vector<vector<int>> A;
bool chk(const Mat&M,int i,vector<int>&c,int j,bool full){int d=M[j][j]-c[j]*c[j]; if(d<0)return 0; if(j<m0)for(int a=0;a<j;a++)if(c[a]*c[j])return 0;
 for(int a=i;a<j;a++){int r=M[a][j]-c[a]*c[j],e=M[a][a]-c[a]*c[a]; if(r*r>d*e)return 0;} return 1;}
void run(const Mat&M,int m);
void go(const Mat&M,int m,int i,vector<int>&c){cn++; if(found||cn>lim)return; int j=c.size(); if(j==k){Mat N=M;for(int a=0;a<k;a++)for(int b=0;b<k;b++)N[a][b]-=c[a]*c[b]; A.push_back(c);run(N,m-1);A.pop_back();return;}
 if(j<i){c.push_back(0);go(M,m,i,c);c.pop_back();return;}
 int R=sqrt(M[j][j]+.01); for(int v=(j==i?1:-R);v<=R;v++){c.push_back(v); bool g=1; if(!A.empty())g=!(vector<int>(c)>vector<int>(A.back().begin(),A.back().begin()+c.size())); if(g&&chk(M,i,c,j,0))go(M,m,i,c); c.pop_back();}}
void run(const Mat&M,int m){if(found||cn>lim)return; int i=0; while(i<k&&!M[i][i])i++; if(i==k){found=true;return;} if(!m)return; vector<int>c; go(M,m,i,c);}
int main(){string nm;int r,N; while(cin>>nm>>m0>>r>>N){k=m0+r; Mat M(k,vector<int>(k)); for(int i=0;i<m0;i++)M[i][i]=2; for(int i=0;i<r;i++)for(int j=0;j<r;j++)cin>>M[m0+i][m0+j]; cn=0;found=false;A.clear();run(M,N); cout<<nm<<" "<<(found?"fits":cn>lim?"?":"none")<<endl;}}
