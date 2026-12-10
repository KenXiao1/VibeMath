(* Independent symbolic checks for Sections 2 and 4. Run with wolframscript -file. *)
ClearAll["Global`*"];
check[label_, claim_] := If[TrueQ[claim], Print["pass  ", label],
  Print["FAIL  ", label, "  ", claim]; Exit[1]];
zero[expr_] := TrueQ[Cancel[Together[expr]] == 0];

d = (1 + 2 Sqrt[2])/7;
cutoff = 2/(1 + 2 d);
check["threshold", FullSimplify[cutoff == (18 - 8 Sqrt[2])/7 && 7 d^2 == 1 + 2 d]];

(* Reference reflection, X > 0. *)
v0 = (1-c)/X;
v1 = (2-c)/(1+X);
overlap = 2 (Integrate[c-(1-X)v, {v, 0, v0}] + Integrate[2-c-(1+X)v, {v, v0, v1}]);
check["reflection", zero[D[overlap, c] - 2 (2 v0-v1)] &&
  zero[(overlap /. c -> 2/(2+X)) - 2/(2+X)]];

g = (r-1)/(r+3);
poly = {{0,0},{1,0},{(r+2)/(r+3),r/(r+3)},{2/(r+3),(r+1)/(r+3)},{0,g}};
check["glide area", zero[Total[MapThread[Det[{#1,#2}]&, {poly, RotateLeft[poly]}]] - 2 r/(r+3)]];
check["glide containment and separation", Resolve[ForAll[r, r>=1,
  And @@ ((#[[1]] >= 0 && #[[2]] >= 0 && #[[1]] + #[[2]]/r <= 1 &&
    #[[2]] - #[[1]] <= g && #[[2]] + (#[[1]] + 2 g)/r <= 1)& /@ poly)], Reals]];

den = (1+b)^2+2 cc b;
k0 = cc b (1-b)/den;
p0 = (1+b)/(cc b);
m = cc/(1+b);
ell = 1/p0+(1+m)k;
area = (1-k)^2/(2 p0) - cc k^2/2 - (1-ell)^2/(2 (p0-m));
check["rotation breakpoints", zero[((1-ell)/(p0-m) /. k->k0) - cc b (1+b)/den] &&
  zero[(ell-(cc+1)k /. k->k0) - (1-k0)/p0]];
check["rotation area and variation", zero[(area /. k->k0) - cc^2 b^2/den] &&
  zero[D[area,k] /. k->k0]];
check["small side", Resolve[ForAll[b, d < b <= 3/5, 32 d^2 b (d+b) > (1+b)^4], Reals]];
check["large side", Resolve[ForAll[b, 3/5 <= b <= 17/20,
  100 b (1+2 b+7 b^2/25) > 21 (1+b)^4], Reals]];

slopes = {e+p,e,p-1,-p,-1};
offsets = {-b,-e a,1-b,b+p a,1};
weights = {z,p/e,1-z,1,(e+1)z+p-1};
check["weighted cancellations", zero[slopes.weights] && zero[offsets.weights-e z-p]];
w[order_] := Sum[With[{i=order[[k]],j=order[[l]]},
    (slopes[[i]]-slopes[[j]])weights[[i]]weights[[j]]/2], {k,1,4},{l,k+1,5}];
orders = {{1,2,4,3,5},{1,2,3,4,5},{1,2,3,5,4}};
check["shallow separator",zero[(w[First[orders]] -
    (1+1/e)(e z+p)^2 (3-2 p)/2) /. z->(1-p)/(1+e)]];
regions = {1/4<=p<=1/2,1/2<=p<=1,p>=1};
Do[
  gap = FullSimplify[(w[orders[[i]]] /. z->1/(2 e) /. e->slope) -
       (1+1/slope)(p+1/2)^2/cutoff];
  check[{"fiber inequality", slope, i},
        Resolve[ForAll[p, Evaluate[regions[[i]]], Evaluate[gap>=0]], Reals]],
  {slope, {(1+Sqrt[2])/2,2/(1+Sqrt[2])}}, {i,1,3}];
