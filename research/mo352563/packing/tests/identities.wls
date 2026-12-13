(* Independent checks of the semialgebraic reduction and determinant signs. *)
dir=DirectoryName[DirectoryName[$InputFileName]];
Get[FileNameJoin[{dir,"Geometry.wl"}]];
Get[FileNameJoin[{dir,"Elimination.wl"}]];
check[name_,claim_] := If[!TrueQ[claim], Print["failed ",name," ",claim];Quit[1]];
tri={{0,0},{1,0},{t,h}};
Do[
  ch={0,1,sigma,delta};r=Last[parts[tri,ch,s,q]]/(1+q^2);
  check["orthogonal",Factor[Transpose[r].r]===IdentityMatrix[2] && Cancel[Det[r]]===delta],
  {sigma,{-1,1}},{delta,{-1,1}}];
(* Opposite edge normals, anchored support contacts and level normalization. *)
{ak,ai,aj}=normals[tri];
grad=-aj-s ak;
check["level",Expand[{grad.tri[[2]]-h,grad.tri[[3]]-h s}] === {0,0}];
check["cut normals",Expand[normals[{{0,0},{s,0},{t,h}}]-{s ak,grad,aj}]===ConstantArray[0,{3,2}]];
(* Two support selections in the extra thin-triangle bound. Both branches
   are independently valid lower bounds on the last mixed term. *)
uv = Take[supports[tri,{0,1,-1,1},s,q],-3];
branch = h (1-q^2) + 2 q (h^2-t (1-t));
switch = 2 q (1-t) - h (1-q^2);
check["low rotation branch",Expand[uv[[1,3]]+uv[[2,3]]+uv[[3,2]]-branch]===0];
check["high rotation branch",Expand[uv[[1,2]]+uv[[2,3]]+uv[[3,2]]-branch-s switch]===0];
check["switch height",Expand[h (1-t)+(h^2-t (1-t)) h - h ((1-t)^2+h^2)]===0];
(* Check the sign reduction for the four named-strategy comparisons. *)
Do[check["radical sign",radicalSign[u,v,m]==sg[u+v Sqrt[m]]],
   {u,{-3,0,3}},{v,{-2,0,2}},{m,{1/3,9/4,3}}];
check["rotation radical",Expand[
    f^2 (1+b)^4-2 (4-2 f)^2 b (1-t+b)-
    (f^2 (1+6 b^2+b^4)-2 (4-2 f)^2 b^2)-
    b (4 f^2 (1+b^2)-2 (4-2 f)^2 (1-t))]===0];
(* Section 4.4. Differentiate only the named rotation, not the envelope. *)
side=Sqrt[x^2+w]; z2=2 side (x+side)/(1+side)^4;
limitD=(1+2 Sqrt[2])/7; here={x->limitD,w->0};
check["horizontal derivative",eq[D[z2,x]/.here,8 limitD (1-limitD)/(1+limitD)^5]];
check["vertical derivative",eq[D[z2,w]/.here,(3-5 limitD)/(1+limitD)^5]];
rotation=4 Sqrt[z2]/(1+2 Sqrt[z2]);
check["rotation limit",eq[rotation/.here,(18-8 Sqrt[2])/7]];
check["rotation coefficient",eq[D[rotation,w]/.here,(1696 Sqrt[2]-2395)/98]];
matrix={{a,b,c},{b,e,f},{c,f,g}};
Do[
  {den,weights,num}=systemData[matrix,face];
  sub=matrix[[face,face]];
  n=Length[face];
  augmented=ArrayFlatten[{{sub,-ConstantArray[1,{n,1}]},{ConstantArray[1,{1,n}],{{0}}}}];
  check[{"border",face},Expand[Det[augmented]-den]===0];
  check[{"stationarity",face},Expand[sub.weights[[face]]-num]===ConstantArray[0,n]];
  check[{"objective",face},Expand[weights.matrix.weights-num den]===0],
  {face,faces}];
(* Includes both determinant signs, zero denominators, segment endpoints and seam q=±1. *)
triangleA={{0,0},{1,0},{21/50,67/100}};
Do[
  ch=Join[pair,{sigma,delta}];
  cost=supports[triangleA,ch,s,q];
  check["bidegree",And@@((Exponent[#,s]<=2&&Exponent[#,q]<=2)& /@ Flatten[cost])];
  Do[
    {sp,qp}=point;
    dat=fixed[triangleA,ch,sp,qp];
    m=dat["D"] (1+qp^2);
    bound=allBounds[m,v (1+qp^2)];
    check["exact comparison",TrueQ[bound/.v->dat["value"]] && !TrueQ[bound/.v->dat["value"]-1/100000]];
    check["positive denominator",1+qp^2>0],
    {point,{{0,-1},{1,1},{1/3,0},{2/5,-2/7}}}],
  {pair,Subsets[Range[0,2],{2}]},{sigma,{-1,1}},{delta,{-1,1}}];
check["flat system",TrueQ[allBounds[ConstantArray[3,{3,3}],3]] &&
                     !TrueQ[allBounds[ConstantArray[3,{3,3}],2]]];
check["isolated lift",project[0<=s<=1&&-1<=q<=1&&s^2==1/2&&q==s&&v==q] =!= False];
Print["all identities passed"]
