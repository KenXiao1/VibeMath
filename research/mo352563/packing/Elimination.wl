(* Exact outer optimization. v is twice the Minkowski sum area, never coverage.
   No strict inequalities are introduced at contacts or chart boundaries. *)
Clear[s,q,v];

(* Tensor Bernstein coefficients certify signs on the entire closed box.
   +/-2 strict, +/-1 weak, 0 identically zero, None means undecided. *)
bernTransform[n_] := bernTransform[n] =
  Table[Binomial[i,j]/Binomial[n,j],{i,0,n},{j,0,n}]
boxSign[expr_,{a_,b_,c_,d_}] := Module[{m,values,signs},
  If[FreeQ[expr,s|q],Return[2 sg[expr]]];
  m=CoefficientList[Expand[expr /. {s->a+(b-a)s,q->c+(d-c)q}],{s,q}];
  If[Length[m]==0,Return[0]];
  values = Flatten[bernTransform[Length[m]-1].m.Transpose[bernTransform[Length[First[m]]-1]]];
  signs=Union[sg /@ values];
  Switch[signs,{1},2,{-1},-2,{0},0,{0,1},1,{-1,0},-1,_,None]]

supportChoices[row_,box_] := Module[{xs=DeleteDuplicates[row],alive,options},
  alive=Select[xs, Function[x, !AnyTrue[xs,Function[y,
     y=!=x && MemberQ[{1,2},boxSign[Expand[y-x],box]]]]]];
  require[Length[alive]>0,"Inconsistent support comparisons."];
  options=Table[{x,And@@(Expand[x-#]>=0& /@ DeleteCases[alive,x]),
                  First[FirstPosition[row,x]]-1},{x,alive}]; options]

(* A comparison may occur in several supports. Make one shared choice of
   weak sign. At zero both choices give the same matrix. *)
contactTuples[choices_] := Module[{keys,groups,indices,ordered},
  ordered=SortBy[#,#[[2]]&]& /@ choices;
  keys=ordered[[All,All,2]];
  groups=DeleteDuplicates[keys];indices=First[FirstPosition[groups,#]]& /@ keys;
  Table[MapThread[Part,{ordered,selection[[indices]]}],
        {selection,Tuples[Range[Length[#]]& /@ groups]}]]

(* Reduce exact differences BEFORE comparing. Direct substitution of long
   radical sums can otherwise leave a comparison unevaluated at equality. *)
holds[formula_,rules_] := Module[{test,chain},
  test[a_,op_,b_] := op[sg[(a-b)/.rules],0];
  chain[terms_] := And@@(test@@#& /@ Partition[terms,3,2]);
  TrueQ[formula /. {
    HoldPattern[Inequality[args__]] :> chain[{args}],
    (op:LessEqual|GreaterEqual|Less|Greater|Equal|Unequal)[args__] :>
      chain[Riffle[{args},op]]}]]

(* Each nonsingular face is retained precisely for nonnegative weights.
   Reversing the score inequality for negative determinants is essential. *)
faceBound[{den_,nums_,num_},rhs_] := With[{diff=Expand[num-rhs den]},
   (den<=0 || Or@@Thread[nums<0] || diff<=0) &&
   (den>=0 || Or@@Thread[nums>0] || diff>=0)]
allBounds[m_,rhs_] := And@@Table[faceBound[systemData[m,f],rhs],{f,faces}]

(* Partially evaluate the literal implications, separately for each sign.
   A vanishing determinant never activates either implication. *)
boundedFace[{den_,nums_,num_},box_,floorV_] := And@@Table[Module[
  {test=boxSign[sign den,box],guards,positive,small,ineq},
  If[MemberQ[{-2,-1,0},test],True,
    positive=boxSign[sign #,box]& /@ nums;
    small=boxSign[Expand[sign (num-floorV (1+q^2) den)],box];
    If[MemberQ[positive,-2] || MemberQ[{-2,-1,0},small],True,
      guards=MapThread[If[MemberQ[{0,1,2},#2],False,sign #1<0]&,{nums,positive}];
      ineq=Expand[sign (num-v (1+q^2) den)]<=0;
      (test=!=2 && sign den<=0) || Or@@guards || ineq]]],{sign,{-1,1}}]

(* On a box with a provably dominant face, replace the seven implications by
   its single score. For all mixtures X, 2M(W,X) <= 2|W|, hence |X| <= |W|.
   If any sign is uncertain, use the literal seven-face epigraph. *)
epigraph[m_,box_,literal_,floorV_] := Module[
  {rhs=v (1+q^2),systems,den,nums,num,sign,face,need,candidate=None},
  systems=systemData[m,#]& /@ faces;
  If[!literal,
    Do[
      face=faces[[j]]; {den,nums,num}=systems[[j]];
      sign=boxSign[den,box];
      If[!MemberQ[{-2,2},sign],Continue[]];
      sign=Sign[sign];
      need=Expand[sign Join[nums[[face]],(num-m.nums)[[Complement[Range[3],face]]]]];
      If[AllTrue[need,MemberQ[{0,1,2},boxSign[#,box]]&],
        candidate={Expand[sign (num-rhs den)]<=0,face};Break[]],
      {j,{3,5,6,4,7,1,2}}]];
  If[candidate===None,{And@@(boundedFace[#,box,floorV]& /@ systems),{}},candidate]]

boxGuard[{a_,b_,c_,d_}] := a<=s<=b && c<=q<=d
cad[formula_,vars_] := Module[{result=CylindricalDecomposition[formula,vars]},
  require[FreeQ[result, CylindricalDecomposition | Exists | ForAll | Resolve | Reduce | $Failed |
                        $Aborted | _Real], "CAD did not return an exact quantifier-free formula."];
  result]
project[formula_] := cad[Exists[{s,q},Evaluate[formula]],v]

chartCases[tri_,region_,floorV_,cap_,literal_,progress_] := Module[
  {chart=region["chart"],box=rat /@ region["bounds"],choices,combos,out={},masks={},
   mask,cells,m,ep,face,formula,base,contacts,entry},
  choices = supportChoices[#,box]& /@ supports[tri,chart,s,q];
  combos = contactTuples[choices];
  Do[
    progress[chart,idx,Length[combos]];
    mask = boxGuard[box] && (And@@DeleteDuplicates[combos[[idx,All,2]]]);
    cells = cad[mask,{s,q}];
    If[cells===False,Continue[]];
    AppendTo[masks,mask];
    contacts = combos[[idx,All,3]];
    m=Expand[matrixFrom[tri[[3,2]] (1+q^2),combos[[idx,All,1]]]];
    {ep,face}=epigraph[m,box,literal,floorV];
    formula = mask && floorV<=v<=cap && ep;
    base = project[formula];
    entry=<|"chart"->chart,"contacts"->contacts,"domain"->exactString[cells],
            "dominantFace"->face,"projection"->exactString[base],
            "feasible"->(base=!=False)|>;
    AppendTo[out,{entry,formula,base}],
    {idx,Length[combos]}];
  require[cad[boxGuard[box] && !(Or@@masks),{s,q}]===False,
          "The support regions did not cover their rectangle."];
  out]

(* The original area is a universal upper bound. For a symmetric triangle
   a single point over v=2C suffices, including singular and tied systems. *)
symmetricCase[tri_,chart_,sp_,qp_] := Module[{m,formula,base,contacts},
  m=fixed[tri,chart,sp,qp];
  formula = (s==sp && q==qp && v==2 tri[[3,2]] && allBounds[m["D"],v]);
  base=project[formula];contacts=m["contacts"];
  {{<|"chart"->chart,"contacts"->contacts,"domain"->exactString[s==sp && q==qp],
     "dominantFace"->{},"projection"->exactString[base],"feasible"->(base=!=False)|>,
     formula,base}}]

optimize[fr_,cover_,literal_,progress_] := Module[
  {tri=fr["triangle"],t,h,epsilon,proxy,cap,lower,step,cases,base,minimum,
   winning,lift,points,sp,qp,choice,report,answer,method,chart,winningIndex},
  {t,h}=tri[[3]];
  proxy=rat /@ cover["proxy"];epsilon=rat[cover["epsilon"]];
  require[0<=epsilon<=1/4 && le[Total[Abs[{t,h}-proxy]],epsilon] && proxy[[2]]>0,
          "The rational proxy does not enclose the requested triangle."];
  lower=2 h;
  step=proxy[[2]]/10^10;
  cap=Ceiling[(2 proxy[[2]]/rat[cover["lower"]]+25 epsilon)/step] step;
  method="Full chart cover and exact epigraph CAD";
  Which[
    eq[t,1/2],method="Area cap and equality CAD";
       cases=symmetricCase[tri,{0,1,-1,-1},1/2,0],
    eq[(1-t)^2+h^2,1],method="Area cap and equality CAD";
       cases=symmetricCase[tri,{0,2,1,-1},1/2,rr[-h/(2-t)]],
    True,
       cases=Join@@Table[chartCases[tri,reg,lower,cap,literal,progress],{reg,cover["regions"]}]];
  require[Length[cases]>0,"There are no support cells."];
  progress["lifting"];
  base=cad[Or@@cases[[All,3]],v];
  require[base=!=False,"No feasible value cell survived the exact cover."];
  minimum=rr[MinValue[{v,base},v,Reals]];
  require[realNumber[minimum] && holds[base,{v->minimum}],"No attained real algebraic minimum."];
  winning=Select[Range[Length[cases]],holds[cases[[#,3]],{v->minimum}]&];
  require[Length[winning]>0,"No lift at the minimum."];
  winningIndex=First[winning];choice=cases[[winningIndex]]; chart=choice[[1]]["chart"];
  lift=cad[choice[[2]] /. v->minimum,{s,q}];
  points=FindInstance[lift,{s,q},Reals];
  require[MatchQ[points,{{__Rule}..}],"Unable to isolate an exact lifting point."];
  {sp,qp}=rr[{s,q}/.First[points]];
  require[realNumber[sp] && realNumber[qp] &&
    holds[choice[[2]],{v->minimum,s->sp,q->qp}],"The lifted sample failed substitution."];
  progress["checking"];
  answer=recoverInField[fr,chart,sp,qp,minimum];
  report=<|"method"->method,"kernel"->$Version,"cap"->exactString[cap],"cells"->cases[[All,1]],
           "projection"->exactString[base],"minimum"->exactString[minimum],
           "winningCells"->winning,"lift"->exactString[lift],"selectedCell"->winningIndex|>;
  Append[answer,"cad"->report]]
