module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Fiedler1973/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and the
-- modules of the libraries this repository requires (of CSLib Frontier, those that Menger's
-- theorem needs), but no Challenge, which holds a copy of the paper's definitions under the
-- library's names. Generate the lines of this repository with
--   { find Fiedler1973 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciSpectral
import all MarkovChains
import all MarkovChains.Basic
import all MarkovChains.Convergence.Basic
import all MarkovChains.Convergence.Contraction
import all MarkovChains.LargeNumbers.SecondMoment
import all MarkovChains.LargeNumbers.TransitionCount
import all MarkovChains.Period.Basic
import all MarkovChains.PerronFrobenius.Basic
import all MarkovChains.Reversible.Basic
import all MarkovChains.Stationary.Basic
import all CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import all CslibFrontier.Algorithms.Lean.MaxFlow.Decomposition
import all CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import all CslibFrontier.Foundations.Combinatorics.Digraph.Connectivity
import all CslibFrontier.Foundations.Combinatorics.Multidigraph.Basic
import all CslibFrontier.Foundations.Combinatorics.Multidigraph.Connectivity
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.Connected
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import all CslibFrontier.Foundations.Combinatorics.SimpleGraph.Separator
import all CslibFrontier.Foundations.Data.List.ConsecutivePairs
import all CslibFrontier.Init
import all CslibFrontier.Tactic.FailureNote
import all CslibFrontier.Tactic.FinsetCard
import all Fiedler1973.Basic.Analysis.DiscreteWirtinger
import all Fiedler1973.Basic.Analysis.Matrix.CourantFischer
import all Fiedler1973.Basic.Analysis.Matrix.EigenvaluesOneSub
import all Fiedler1973.Connectivity.Basic
import all Fiedler1973.Connectivity.Edge
import all Fiedler1973.Connectivity.LowerBound
import all Fiedler1973.Connectivity.Vertex
import all Fiedler1973.Defs
import all Fiedler1973.Examples.Connectivity
import all Fiedler1973.Examples.PathCycle
import all Fiedler1973.Examples.Table
import all Fiedler1973.External.Courant.MinMax
import all Fiedler1973.External.Fiedler1972.Bounds
import all Fiedler1973.External.MacDuffee1933.KroneckerSum
import all Fiedler1973.External.PerronFrobenius.Simple
import all Fiedler1973.External.Whitney1932.DisjointPaths
import all Fiedler1973.Introduction.Connected
import all Fiedler1973.Introduction.Matrix
import all Fiedler1973.Preliminaries
import all Fiedler1973.Properties.Complement
import all Fiedler1973.Properties.Complete
import all Fiedler1973.Properties.Consequences
import all Fiedler1973.Properties.Monotone
import all Fiedler1973.Properties.Product
import all Fiedler1973.Properties.Removal
import all Fiedler1973.Properties.Valency
import all Fiedler1973.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("perron-frobenius", ``External.PerronFrobenius.eigenvector_unique),
   ("courant:maximin", ``External.Courant.maximin),
   ("courant:minimax", ``External.Courant.minimax),
   ("macduffee", ``External.MacDuffee1933.roots_charpoly_kroneckerSum),
   ("whitney", ``External.Whitney1932.exists_disjoint_paths),
   ("fiedler1972:1", ``External.Fiedler1972.two_mul_one_sub_cos_mul_le),
   ("fiedler1972:2", ``External.Fiedler1972.one_sub_two_mul_le)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("intro:entries", ``Fiedler1973.lapMatrix_entries),
   ("intro:factor", ``Fiedler1973.lapMatrix_eq_mul_transpose),
   ("intro:matrix", ``Fiedler1973.lapMatrix_properties),
   ("intro:lambda1", ``Fiedler1973.smallest_eigenvalue_eq_zero),
   ("perron-frobenius", ``External.PerronFrobenius.eigenvector_unique),
   ("intro:zero", ``Fiedler1973.algebraicConnectivity_eq_zero_iff),
   ("sec2:eigenvector", ``Fiedler1973.hasEigenvector_one),
   ("courant:maximin", ``External.Courant.maximin),
   ("courant:minimax", ``External.Courant.minimax),
   ("sec2:courant", ``Fiedler1973.secondSmallestEigenvalue_isLeast),
   ("sec2:min", ``Fiedler1973.algebraicConnectivity_isLeast),
   ("3.1:matrix", ``Fiedler1973.lapMatrix_sup_of_disjoint),
   ("3.1", ``Fiedler1973.theorem3_1),
   ("3.2", ``Fiedler1973.corollary3_2),
   ("3.3:matrix", ``Fiedler1973.lapMatrix_blocks),
   ("3.3:eigenvector", ``Fiedler1973.lapMatrix_mulVec_extend),
   ("3.3:one", ``Fiedler1973.sub_one_le_algebraicConnectivity_induce),
   ("3.3", ``Fiedler1973.theorem3_3),
   ("3.4:matrix", ``Fiedler1973.lapMatrix_boxProd),
   ("macduffee", ``External.MacDuffee1933.roots_charpoly_kroneckerSum),
   ("3.4", ``Fiedler1973.theorem3_4),
   ("lemma3.5:tilde", ``Fiedler1973.posSemidef_tilde),
   ("lemma3.5", ``Fiedler1973.lemma3_5),
   ("3.5", ``Fiedler1973.theorem3_5),
   ("remark3.5:gram", ``Fiedler1973.exists_gram),
   ("remark3.5:4", ``Fiedler1973.remark3_5),
   ("remark3.5:tilde", ``Fiedler1973.remark3_5_tilde),
   ("remark3.5:graph", ``Fiedler1973.remark3_5_graph),
   ("3.6", ``Fiedler1973.theorem3_6),
   ("3.7:sum", ``Fiedler1973.lapMatrix_add_lapMatrix_compl),
   ("3.7:J", ``Fiedler1973.dotProduct_sub_mulVec),
   ("3.7:5", ``Fiedler1973.equation5),
   ("3.7.1", ``Fiedler1973.theorem3_7_1),
   ("3.7:6", ``Fiedler1973.inequality6),
   ("3.7.2:sum", ``Fiedler1973.lapMatrix_directSum),
   ("3.7.2", ``Fiedler1973.theorem3_7_2),
   ("3.7.3", ``Fiedler1973.theorem3_7_3),
   ("3.7:union", ``Fiedler1973.lapMatrix_sup),
   ("3.7.4", ``Fiedler1973.theorem3_7_4),
   ("3.7.5:norm", ``Fiedler1973.norm_lapMatrix),
   ("3.7.5", ``Fiedler1973.theorem3_7_5),
   ("3.8", ``Fiedler1973.theorem3_8),
   ("3.9:complete", ``Fiedler1973.complementaryConnectivity_top),
   ("3.9", ``Fiedler1973.theorem3_9),
   ("3.9:fails", ``Fiedler1973.theorem3_9_fails),
   ("3.10", ``Fiedler1973.theorem3_10),
   ("3.11", ``Fiedler1973.theorem3_11),
   ("3.11:fails", ``Fiedler1973.theorem3_11_fails),
   ("3.12", ``Fiedler1973.theorem3_12),
   ("4.1", ``Fiedler1973.theorem4_1),
   ("whitney", ``External.Whitney1932.exists_disjoint_paths),
   ("4.2:paths", ``Fiedler1973.exists_vertexConnectivity_paths),
   ("4.2", ``Fiedler1973.theorem4_2),
   ("4.3:matrix", ``Fiedler1973.stochastic_matrix),
   ("fiedler1972:1", ``External.Fiedler1972.two_mul_one_sub_cos_mul_le),
   ("fiedler1972:2", ``External.Fiedler1972.one_sub_two_mul_le),
   ("4.3:1", ``Fiedler1973.theorem4_3_first),
   ("4.3:2", ``Fiedler1973.theorem4_3_second),
   ("4.3:better", ``Fiedler1973.theorem4_3_better),
   ("4.3:better-fails", ``Fiedler1973.theorem4_3_better_fails),
   ("4.4:path-a", ``Fiedler1973.algebraicConnectivity_pathGraph),
   ("4.4:path-ev", ``Fiedler1973.connectivity_pathGraph),
   ("4.4:path", ``Fiedler1973.theorem4_4_path),
   ("4.4:circuit-a", ``Fiedler1973.algebraicConnectivity_cycleGraph),
   ("4.4:circuit-ev", ``Fiedler1973.connectivity_cycleGraph),
   ("4.4:circuit", ``Fiedler1973.theorem4_4_circuit),
   ("4.4:star-ev", ``Fiedler1973.connectivity_starGraph),
   ("4.4:star", ``Fiedler1973.theorem4_4_star),
   ("4.4:star-fails", ``Fiedler1973.theorem4_4_star_fails),
   ("4.4:complete-ev", ``Fiedler1973.connectivity_top),
   ("4.4:complete", ``Fiedler1973.theorem4_4_complete),
   ("4.4:cube-ev", ``Fiedler1973.connectivity_cube),
   ("4.4:cube", ``Fiedler1973.theorem4_4_cube),
   ("4.4:cube-fails", ``Fiedler1973.theorem4_4_cube_fails)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Fiedler1973/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Fiedler1973Challenge.algebraicConnectivity_eq_zero_iff,
   ``Fiedler1973Challenge.algebraicConnectivity_isLeast,
   ``Fiedler1973Challenge.theorem3_1,
   ``Fiedler1973Challenge.corollary3_2,
   ``Fiedler1973Challenge.theorem3_3,
   ``Fiedler1973Challenge.theorem3_4,
   ``Fiedler1973Challenge.theorem3_5,
   ``Fiedler1973Challenge.lemma3_5,
   ``Fiedler1973Challenge.remark3_5,
   ``Fiedler1973Challenge.remark3_5_graph,
   ``Fiedler1973Challenge.theorem3_6,
   ``Fiedler1973Challenge.theorem3_7_1,
   ``Fiedler1973Challenge.equation5,
   ``Fiedler1973Challenge.inequality6,
   ``Fiedler1973Challenge.theorem3_7_2,
   ``Fiedler1973Challenge.theorem3_7_3,
   ``Fiedler1973Challenge.theorem3_7_4,
   ``Fiedler1973Challenge.theorem3_7_5,
   ``Fiedler1973Challenge.theorem3_8,
   ``Fiedler1973Challenge.theorem3_9,
   ``Fiedler1973Challenge.theorem3_10,
   ``Fiedler1973Challenge.theorem3_11,
   ``Fiedler1973Challenge.theorem3_12,
   ``Fiedler1973Challenge.theorem4_1,
   ``Fiedler1973Challenge.theorem4_2,
   ``Fiedler1973Challenge.theorem4_3_first,
   ``Fiedler1973Challenge.theorem4_3_second,
   ``Fiedler1973Challenge.theorem4_3_better,
   ``Fiedler1973Challenge.theorem4_4_path,
   ``Fiedler1973Challenge.theorem4_4_circuit,
   ``Fiedler1973Challenge.theorem4_4_star,
   ``Fiedler1973Challenge.theorem4_4_complete,
   ``Fiedler1973Challenge.theorem4_4_cube]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Fiedler1973` (`Basic/`, `External/`,
the paper's library and the Solution), but not the Challenge, or of a library that this repository
requires beyond Mathlib and CSLib. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Fiedler1973.Challenge &&
    [`Fiedler1973, `NetSciSpectral, `NetworkScience, `MarkovChains, `CslibFrontier].any
      (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
