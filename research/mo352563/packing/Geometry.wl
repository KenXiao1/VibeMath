(* MO 352563. All predicates on sample points are real algebraic sign tests.
   The variables s,q,v in Elimination.wl are formal indeterminates. *)

fail[message_] := Throw[<|"error" -> message|>, "packing"]
require[condition_, message_] := If[!TrueQ[condition], fail[message]]
exactString[x_] := ToString[x, InputForm, PageWidth -> Infinity]
rr[x_] := RootReduce[x]
sg[x_] := Module[{a = Sign[rr[x]]},
  require[MemberQ[{-1,0,1},a], "An algebraic sign could not be decided."]; a]
eq[x_,y_] := sg[x-y] == 0
le[x_,y_] := sg[y-x] >= 0
(* MaximalBy uses expression ordering for Root objects. Compare their values. *)
argMax[xs_] := Fold[If[sg[xs[[#2]]-xs[[#1]]] > 0,#2,#1]&,1,Range[2,Length[xs]]]
largest[xs_] := xs[[argMax[xs]]]
realNumber[x_] := TrueQ[Element[x, Reals]] && TrueQ[Element[x, Algebraics]] && FreeQ[x, _Real]
int[str_] := Module[{neg = StringStartsQ[str,"-"], digits},
  digits = If[neg, StringDrop[str,1], str];
  require[StringMatchQ[digits, DigitCharacter..], "Invalid integer."];
  If[neg, -1, 1] FromDigits[digits]]
rat[str_] := Module[{args = int /@ StringSplit[str,"/"]},
  require[Length[args] == 1 || (Length[args] == 2 && Last[args] > 0), "Invalid rational."];
  First[args] / If[Length[args] == 2, Last[args], 1]]

(* A small whitelist of arithmetic trees. No source strings are evaluated. *)
decode[{"rat", a_String, b_String}] := int[a]/int[b]
decode[tree_List] := Module[{op = First[tree], args = decode /@ Rest[tree], x, roots},
  rr[Switch[op,
    "neg", -First[args], "add", Total[args], "sub", First[args]-Last[args],
    "mul", Times @@ args,
    "div", require[sg[Last[args]] != 0, "Zero denominator."]; First[args]/Last[args],
    "sqrt", require[sg[First[args]] >= 0, "A real square root needs a nonnegative argument."];
            Sqrt[First[args]],
    "root", roots = x /. Solve[Rest[args].Table[x^k,{k,0,Length[args]-2}] == 0,x,Reals];
            (* Solve can return repeated polynomial roots with multiplicity. *)
            roots = DeleteDuplicates[rr[roots],eq];
            require[1 <= First[args] <= Length[roots], "Real root index is out of range."];
            Sort[roots,le][[First[args]]],
    _, fail["Invalid number tree."]]]]

area2[p_] := Total[MapThread[Det[{#1,#2}]&, {p,RotateLeft[p]}]]
normals[p_] := ({#[[2]],-#[[1]]}& /@ (RotateLeft[p]-p))
frame[vertices_] := Module[{pair,i,j,k,base,delta,l2,orient,vertical,t,h,dist},
  require[Dimensions[vertices] == {3,2} && AllTrue[Flatten[vertices],realNumber],
          "Need three real algebraic vertices."];
  dist[{a_,b_}] := With[{d=vertices[[b]]-vertices[[a]]}, rr[d.d]];
  pair = With[{pairs=Subsets[Range[3],{2}]}, pairs[[argMax[dist /@ pairs]]]];
  {i,j} = pair; k = 6-i-j;
  If[!le[dist[{i,k}],dist[{j,k}]],{i,j}={j,i}];
  base = rr[vertices[[j]]-vertices[[i]]]; delta = rr[vertices[[k]]-vertices[[i]]];
  orient = sg[Det[{base,delta}]];
  require[orient != 0, "Zero area. Move a vertex off the line."];
  l2 = rr[base.base]; vertical = orient {-base[[2]],base[[1]]};
  {t,h} = rr[{base.delta,vertical.delta}/l2];
  <|"vertices"->vertices, "order"->{i,j,k}-1, "origin"->vertices[[i]],
    "linear"->{base,vertical}, "scale2"->l2, "triangle"->{{0,0},{1,0},{t,h}}|>]

(* The proxy is certified against the original input again before any pruning is used. *)
proxyFor[fr_] := Module[{apex=Last[fr["triangle"]], p, unit=10^40, eps},
  If[AllTrue[apex, MatchQ[#, _Integer | _Rational]&], p=apex; eps=0,
    While[le[unit apex[[2]],2] && unit < 10^240, unit *= 10^20];
    p = Floor[unit apex]/unit; eps = 2/unit];
  require[p[[2]]>0 && le[Total[Abs[apex-p]],eps], "Unable to enclose this algebraic altitude."];
  <|"proxy"->Map[exactString,p], "epsilon"->exactString[eps]|>]

parts[tri_,chart_,sp_,qp_] := Module[{i,j,sign,delta,z,u,w,r},
  {i,j,sign,delta} = chart+{1,1,0,0};
  z = (1-sp) tri[[i]] + sp tri[[j]];
  u = ReplacePart[tri,j->z]; w = ReplacePart[tri,i->z];
  r = sign {{1-qp^2,-2 delta qp},{2 qp,delta (1-qp^2)}};
  {z,u,w,r}]

(* Twelve maxima of three dot products. All entries are multiplied by 1+q^2.
   U inherits a cyclic order from T, also when it collapses to a segment. *)
supports[tri_,chart_,sp_,qp_] := Module[{z,u,w,r,nt,rt,rw},
  {z,u,w,r} = parts[tri,chart,sp,qp]; nt = normals[tri];
  rt = tri.Transpose[r]; rw = w.Transpose[r];
  Expand[Join[nt.Transpose[rt], nt.Transpose[rw], (nt.Transpose[r]).Transpose[u],
              normals[u].Transpose[rw]]]]
matrixFrom[base_,costs_] := Module[{b,c,f,g},
  {b,c,f,g} = Total /@ Partition[costs,3];
  {{base,b,base+c},{b,base,base+f},{base+c,base+f,base+2 g}}]

(* Cramer's rule with a row of ones. The sum of the numerators is the
   determinant of [M,-1;1^T,0]. This remains valid when M itself is singular. *)
faces = Rest[Subsets[Range[3]]];
systemData[matrix_,face_] := Module[{m=matrix[[face,face]],nums,den,score,full},
  nums = Table[Expand[Det[ReplacePart[m,j->ConstantArray[1,Length[face]]]]],{j,Length[face]}];
  den = Expand[Total[nums]]; score=Expand[Det[m]];
  full = ReplacePart[{0,0,0},Thread[face->nums]];
  {den,full,score}]

seven[m_] := Module[{candidates,best,states,valid},
  candidates = Table[Module[{den,nums,num,w,c},
    {den,nums,num} = rr[systemData[m,face]];
    If[sg[den] == 0, <|"determinant"->den, "weights"->Null,"value"->Null|>,
      w=rr[nums/den]; c=rr[num/den];
      require[eq[Total[w],1] && eq[w.m.w,c], "Stationary system failed."];
      <|"determinant"->den,"weights"->w,"value"->c|>]],{face,faces}];
  states = (Which[#["weights"]===Null,"singular",
                 AnyTrue[#["weights"],sg[#]<0&],"outside",True,"retained"]& /@ candidates);
  valid = Pick[candidates,states,"retained"];
  best = valid[[argMax[#["value"]& /@ valid]]];
  states = MapThread[If[#2=="retained" && eq[#1["value"],best["value"]],"maximum",#2]&,
                     {candidates,states}];
  {best["value"],best["weights"],states,candidates}]

fixed[tri_,chart_,sp_,qp_] := Module[{dots,contacts,m,score,weights,states,all},
  require[le[0,sp] && le[sp,1] && le[-1,qp] && le[qp,1], "Invalid direction parameters."];
  dots = rr[supports[tri,chart,sp,qp]/(1+qp^2)];
  contacts = argMax /@ dots;
  m = rr[matrixFrom[Last[Last[tri]],MapThread[Part,{dots,contacts}]]];
  {score,weights,states,all} = seven[m];
  require[AllTrue[rr[score-m.weights],sg[#]>=0&],"First variation failed."];
  <|"value"->score,"weights"->weights,"D"->m,"faces"->all,
    "faceStates"->states,"contacts"->contacts-1|>]

pointBefore[p_,r_] := If[eq[p[[1]],r[[1]]], le[p[[2]],r[[2]]], le[p[[1]],r[[1]]]]
chain[points_] := Module[{stack={}},
  Do[While[Length[stack]>1 &&
      sg[Det[{stack[[-1]]-stack[[-2]],point-stack[[-1]]}]]<=0,stack=Most[stack]];
     AppendTo[stack,point],{point,points}]; Most[stack]]
hull[points_] := Module[{sorted=Sort[DeleteDuplicates[rr[points]],pointBefore]},
  If[Length[sorted]<2, sorted, Join[chain[sorted],chain[Reverse[sorted]]]]]
mink[a_,b_] := hull[Flatten[Table[x+y,{x,a},{y,b}],1]]
anchor[poly_,tri_,i_] := Module[{ns,offset},
  ns=normals[tri][[{Mod[i-2,3]+1,i}]];
  offset = LinearSolve[ns, ns.tri[[i]]-(largest[poly.#]& /@ ns)];
  rr[(#+offset)& /@ poly]]

mapNumbers[f_,a_Association] := Map[mapNumbers[f,#]&,a]
mapNumbers[f_,a_List] := Map[mapNumbers[f,#]&,a]
mapNumbers[_,Null] := Null
mapNumbers[f_,a_] := f[a]
toView[x_] := If[eq[x,0],0,N[N[x,24],MachinePrecision]]
numberString[x_] := exactString[RootReduce[x]]

(* Narrow enough to resolve F-K in the positive-height sweep, even when
   rounding F and K separately to machine numbers would erase their gap. *)
rootRecord[a_] := Module[{x,poly,d=2^128,bounds},
  poly = MinimalPolynomial[a,x];
  If[Exponent[poly,x]==1, bounds={a,a},
     bounds={Floor[d a],Ceiling[d a]}/d;
     While[CountRoots[poly,{x,First[bounds],Last[bounds]}] =!= 1,
       d*=2; bounds={Floor[d a],Ceiling[d a]}/d]];
  <|"coefficients"->(exactString /@ CoefficientList[poly,x]),
    "isolation"->(exactString /@ bounds)|>]

(* Compare the optimum with all four constructions of Section 2, without
   enlarging the field with side-length radicals. For the rotation the
   remaining expression is u+v Sqrt[b2]. Only square opposing signs. *)
radicalSign[u_,v_,b2_] := Module[{su=sg[u],sv=sg[v]},
  Which[su==0,sv,sv==0 || su==sv,su,True,su sg[u^2-v^2 b2]]]
strategySigns[tri_,f_] := Module[{t,h,a2,b2,u,v,signs},
  {t,h}=Last[tri]; a2=t^2+h^2; b2=(1-t)^2+h^2;
  u=f^2 (1+6 b2+b2^2)-2 (4-2 f)^2 b2;
  v=4 f^2 (1+b2)-2 (4-2 f)^2 (1-t);
  signs=<|"reflection"->sg[f (3-2 t)-2],
          "apexGlide"->sg[f^2 b2-(4-3 f)^2 a2],
          "baseGlide"->sg[f^2-(4-3 f)^2 b2],
          "rotation"->radicalSign[u,v,b2]|>;
  require[AllTrue[Values[signs],#>=0&],"A named construction exceeds the projected optimum."];
  require[sg[128-(18-7 f)^2]>0,"The projected value failed the strict coverage check."];
  signs]

recover[fr_,chart_,sp_,qp_,target_] := Module[
  {tri=fr["triangle"],data,i,j,k,z,u,w,r,rt,rw,g3,ws,weights,score,m,coverage,
   scaled,p,y,ns,edge,normal,offset,lo,hi,level,line,area,world,output,slack},
  data = fixed[tri,chart,sp,qp]; score = data["value"]; weights = data["weights"];
  m = data["D"]; slack = rr[score-m.weights];
  (* The projected value may be in a different representation. Only this
     comparison needs it, so avoid converting it into the working field. *)
  require[RootReduce[score-target]===0,"The CAD lift disagrees with the seven-face maximum."];
  {i,j} = Take[chart,2]+1; k=6-i-j;
  {z,u,w,r}=rr[parts[tri,chart,sp,qp]]; r=rr[r/(1+qp^2)];
  require[rr[Transpose[r].r]===IdentityMatrix[2],"Orthogonality failed."];
  rt=hull[tri.Transpose[r]]; rw=hull[w.Transpose[r]];
  g3=mink[hull[u],rw];
  (* Independent of support selection, check the mixed matrix by direct
     polygon sums and shoelace, including the reflected generators. *)
  With[{generators={tri,rt,g3}},
    Do[With[{a=generators[[j1]],b=generators[[j2]]},
      require[eq[area2[mink[a,b]]-area2[a]-area2[b],2 m[[j1,j2]]],
              "Mixed area disagrees with the direct polygon sum."]],
      {j1,3},{j2,j1,3}]];
  ws=Fold[mink,{{0,0}},MapThread[Times,{weights,{tri,rt,g3}}]];
  coverage=rr[2 area2[tri]/score]; scaled=rr[coverage ws/2];
  p=anchor[scaled,tri,i]; y=anchor[scaled.r,tri,j];
  edge=z-tri[[k]]; normal={edge[[2]],-edge[[1]]};
  normal=rr[normal/(normal.(tri[[j]]-tri[[i]]))]; offset=rr[-normal.tri[[i]]];
  lo=rr[largest[p.normal]+offset]; hi=rr[-largest[-y.normal]+offset];
  level=rr[(lo+hi)/2];
  require[le[lo,hi] && sg[lo]>0 && sg[1-hi]>0 && eq[normal.tri[[k]]+offset,sp],
          "Separator check failed."];
  line=rr[{(1-level) tri[[i]]+level tri[[j]],
    If[le[level,sp],(1-level/sp) tri[[i]]+level/sp tri[[k]],
       ((1-level) tri[[k]]+(level-sp) tri[[j]])/(1-sp)]}];
  ns=normals[tri];
  require[And@@MapThread[le[largest[Join[p,y].#1],#1.#2]&,{ns,tri}],"Containment failed."];
  require[Length[DeleteDuplicates[rr[y-p.r]]]==1,"Congruence failed."];
  require[eq[area2[ws],score] && eq[area2[p],coverage area2[tri]/2] &&
          eq[area2[p],Abs[area2[y]]] && sg[coverage]>0 && le[coverage,1],"Area check failed."];
  world[point_] := rr[fr["origin"]+point.fr["linear"]];
  area=rr[area2[tri] fr["scale2"]/2];
  output=<|"vertices"->fr["vertices"],"triangle"->tri,"s"->sp,"q"->qp,"z"->z,
           "U"->hull[u],"V"->hull[w],"RT"->rt,"RV"->rw,"G3"->g3,"W"->ws,
           "R"->r,"D"->m,"weights"->weights,"value"->score,"slack"->slack,"faces"->data["faces"],
           "normal"->normal,"offset"->offset,"level"->level,"line"->(world /@ line),
           "pieces"->{world /@ p,world /@ y},"coverage"->coverage,"wasteFraction"->rr[1-coverage],"area"->area,
           "pieceArea"->rr[area coverage/2],"wastedArea"->rr[area (1-coverage)]|>;
  <|"geometry"->mapNumbers[toView,Append[output,"unit"-><|"pieces"->{p,y},"line"->line|>]],
    "exact"->mapNumbers[numberString,output],
    "order"->fr["order"],"chart"->chart,"faceStates"->data["faceStates"],
    "strategySigns"->strategySigns[tri,coverage],
    "contacts"->data["contacts"],"roots"->Map[rootRecord,KeyTake[output,{"coverage","value","s","q"}]]|>]

(* For rational data a support equality linear in s often expresses s in
   Q(q) directly. Compare with the CAD sample before using any such identity.
   This is only an optimization of field conversion, after the exact lift. *)
contactField[fr_,chart_,sp_,qp_] := Module[{y,diffs,found,pts=Flatten[fr["vertices"]]},
  If[MatchQ[qp,_Integer|_Rational] || !AllTrue[pts,MatchQ[#,_Integer|_Rational]&],
     Return[$Failed]];
  y=ToNumberField[qp];
  If[Head[y]=!=AlgebraicNumber,Return[$Failed]];
  If[MatchQ[sp,_Integer|_Rational], Return[Join[{y,sp},pts]]];
  diffs=DeleteDuplicates[Expand[Subtract@@#]& /@
    Flatten[Subsets[#,{2}]& /@ supports[fr["triangle"],chart,s,y],1]];
  found=SelectFirst[DeleteDuplicates[(-Coefficient[#,s,0]/Coefficient[#,s,1])& /@
       Select[diffs,Exponent[#,s]===1&]],RootReduce[#-sp]===0&,$Failed];
  If[found===$Failed,$Failed,Join[{y,found},pts]]]

(* Work in one ordered real field for the entire reconstruction. In particular
   repeated hull predicates must not repeatedly build composita of conjugate
   Root objects. Prefer q as a primitive element, but never assume it suffices. *)
recoverInField[fr_,chart_,sp_,qp_,value_] := Module[{xs,ys,fr2},
  xs=Join[{qp,sp}, Flatten[fr["vertices"]]];
  If[AllTrue[xs,MatchQ[#,_Integer|_Rational]&],Return[recover[fr,chart,sp,qp,value]]];
  ys=contactField[fr,chart,sp,qp];
  If[ys===$Failed && !MatchQ[qp,_Integer|_Rational],
     ys=Quiet[Check[ToNumberField[xs,qp],$Failed]]];
  If[!ListQ[ys] || Length[ys]!=Length[xs],ys=ToNumberField[xs]];
  require[ListQ[ys] && Length[ys]==Length[xs] && And@@MapThread[eq,{xs,ys}],
          "The common number field could not be verified."];
  Block[{rr=Identity},
    fr2=frame[Partition[Drop[ys,2],2]];
    require[fr2["order"]===fr["order"],"Vertex order changed during field conversion."];
    recover[fr2,chart,ys[[2]],ys[[1]],value]]]
