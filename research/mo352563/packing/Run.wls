(* Launched in a fresh kernel. The parent controls a private directory and
   enforces a wall-clock deadline including startup and external CAD calls. *)
$HistoryLength = 0;
rootDirectory = DirectoryName[$InputFileName];
Get[FileNameJoin[{rootDirectory,"Geometry.wl"}]];
Get[FileNameJoin[{rootDirectory,"Elimination.wl"}]];
jobDirectory = Environment["VIBEMATH_JOB"];
jobFile[name_] := FileNameJoin[{jobDirectory,name}]
request = Import[jobFile["input.json"],"RawJSON"];
progress[chart_,idx_,n_] := Export[jobFile["progress.json"],
  <|"stage"->"cad","chart"->chart,"case"->idx,"cases"->n|>,"RawJSON","Compact"->True]
progress[stage_String] := Export[jobFile["progress.json"],<|"stage"->stage|>,"RawJSON","Compact"->True]
run[] := Module[{fr},
  fr=frame[Map[decode,request["vertices"],{2}]];
  If[request["action"]=="normalize",proxyFor[fr],
    optimize[fr,request["cover"],TrueQ[request["allFaces"]],progress]]]
response=Catch[TimeConstrained[
  MemoryConstrained[run[],1536*1024^2,<|"error"->"Wolfram memory limit reached. No optimum was issued."|>],
  request["seconds"],<|"timeout"->True|>],"packing"];
If[!AssociationQ[response],response=<|"error"->"Exact evaluation did not finish."|>];
Export[jobFile["result.json"],response,"RawJSON","Compact"->True];
Quit[]
