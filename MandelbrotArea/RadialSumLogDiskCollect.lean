module

public import MandelbrotArea.RadialSumLogDiskEndpoint
public import MandelbrotArea.RadialSumMovingNewton
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One rational parameter polynomial for any finite set of periods
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate Classical

namespace MandelbrotArea.Periods.RadialSum.LogDisk
noncomputable section

open NeutralCycle Arc
open Real (circleAverage)
variable {U V : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g : ℂ → ℂ} {r s x y B : ℝ}
open TracePair

/-- The power sums and degree used for one finite set of periods.
They use rational trace data and polynomial degrees alone. -/
@[expose] public def powers (I : Finset ℕ) (w : ℂ) (j : ℕ) :=
  ∑ p ∈ I, if p = 0 then 0 else Moving.power p j w

@[expose] public def degree (I : Finset ℕ) :=
  ∑ p ∈ I, Arithmetic.count p

@[expose] public def parameter (I : Finset ℕ) (w c : ℂ) :=
  (Moving.recover (powers I w) (degree I)).eval c

@[expose] public def family (I : Finset ℕ) := I.biUnion Collar.block

public lemma disjoint (I : Finset ℕ) : (I : Set ℕ).PairwiseDisjoint Collar.block := by
  intro i _ j _ h
  exact Finset.disjoint_left.mpr fun U e f ↦
    h ((Collar.mem_block.mp e).symm.trans (Collar.mem_block.mp f))

public theorem degree_eq (I : Finset ℕ) :
    degree I = Fintype.card ↥(family I) := by
  rw [degree,Fintype.card_coe,family,Finset.card_biUnion (disjoint I)]
  exact Finset.sum_congr rfl fun p _ ↦ (Arithmetic.count_eq p).trans (Fintype.card_coe _)

public theorem powers_eq (I : Finset ℕ) (l : ‖w‖ ≤ 1) (j : ℕ) :
    powers I w j = ∑ u : ↥(family I), extended u.val w ^ j := by
  change _ = ∑ u ∈ (family I).attach, extended u.val w ^ j
  rw [Finset.sum_attach _ (fun U ↦ extended U w ^ j),family,Finset.sum_biUnion (disjoint I)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with _|p
  · simp [Exterior.empty]
  rw [ite_eq_right (Nat.succ_ne_zero _),Moving.power_eq (Nat.succ_pos _) _ l]
  exact Finset.sum_attach _ (fun U ↦ extended U w ^ j)

public theorem parameter_eq (I : Finset ℕ) (l : ‖w‖ ≤ 1) :
    parameter I w = fun z ↦ ∏ U ∈ family I, (z-extended U w) := by
  funext z
  rw [parameter,degree_eq,Moving.recover_eq (fun u : ↥(family I) ↦ extended u.val w)
    _ (powers_eq I l),Moving.monicPart,Lagrange.eval_nodal]
  exact Finset.prod_attach _ (fun U ↦ z-extended U w)

public theorem parameter_moment (I : Finset ℕ) (l : ‖w‖ ≤ 1) :
    potential (parameter I w) =
      (family I).card*offset+∑ U ∈ family I, ‖extended U w‖^2 := by
  rw [parameter_eq I l]
  exact polynomial _ (fun U ↦ extended U w) (fun U _ ↦ Exterior.chart_bound U l)

end
end MandelbrotArea.Periods.RadialSum.LogDisk
