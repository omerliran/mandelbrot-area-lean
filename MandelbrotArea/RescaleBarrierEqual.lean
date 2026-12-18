module

public import MandelbrotArea.RescaleBarrierLower
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# A repeated critical value forces an earlier visit at the same scale
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contraction.Carve Schottky Contacts
namespace Span
variable {D H M α β γ η ι : ℝ} {Y Z W : ℂ → ℂ}

namespace Barrier
open Ramified.Landing.FullPull.Gap
variable {C L : ℝ} {S : Set ℂ}

public lemma equal (k : IsCompact S) (o : a ∈ solid S)
    (u : ∀ x ∈ solid S, critical i x ≠ 0) (h : critical n a = critical i a)
    (m : ∀ y ∈ S, AtScale y n n B) :
    ∃ y ∈ S, AtScale y i n (4*B) := by
  have e : ∃ y ∈ S, ‖critical i y‖ ≤ 2*‖critical n y‖ := by
    by_contra! r
    apply Circuit.divide (f:=fun z ↦ critical n z/critical i z) a o (Envelope.compact k)
      (fun z t ↦ (critical_entire n z).div (critical_entire i z) (u _ t)) _
      (by rw [h,div_self (u _ o)])
    intro z t
    have j := Envelope.rim k.isClosed t
    rw [norm_div,← mul_div_assoc,
      div_le_iff₀ (norm_pos_iff.mpr (u _ (Envelope.subset S j))),one_mul]
    exact (r _ j).le
  obtain ⟨y,t,w⟩ := e
  refine ⟨y,t,fun z j ↦ ?_⟩
  have g := pow_le_pow_left₀ (norm_nonneg _) w 2
  rw [mul_pow] at g
  linarith only [g,m y t z j]

public lemma inverse (k : IsCompact S) (o : a ∈ solid S)
    (u : ∀ x ∈ solid S, ∀ j ≤ i, critical j x ≠ 0)
    (m : ∀ y ∈ S, 1 ≤ B*‖dyn y (i+1)‖) :
    1 ≤ B*‖dyn a (i+1)‖ := by
  let f := fun x ↦ (dyn x (i+1))⁻¹
  have g (x) (t : x ∈ solid S) : dyn x (i+1) ≠ 0 :=
    dyn_before_return (fun j l ↦ u _ t j (Nat.le_of_lt_succ l))
  have d (x) (t : x ∈ solid S) : AnalyticAt ℂ f x := (dyn_analytic x _).inv (g _ t)
  have M : DiffContOnCl ℂ f (solid S) := by
    refine ⟨fun x t ↦ (d x t).differentiableAt.differentiableWithinAt,?_⟩
    rw [(Envelope.closed S).closure_eq]
    exact fun x t ↦ (d x t).continuousAt.continuousWithinAt
  have v (x) (t : x ∈ solid S) : ‖f x‖ ≤ B ↔ 1 ≤ B*‖dyn x (i+1)‖ := by
    unfold f
    rw [norm_inv,← one_div,div_le_iff₀ (norm_pos_iff.mpr (g x t))]
  apply (v _ o).mp
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (Envelope.compact k).isBounded M _
    (subset_closure o)
  intro z t
  have j := Envelope.rim k.isClosed t
  exact (v z (Envelope.subset S j)).mpr (m z j)

end Barrier

end Span

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
