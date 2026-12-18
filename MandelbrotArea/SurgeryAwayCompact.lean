module

public import MandelbrotArea.SurgeryAway
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Uniform exclusion away from the base parameter
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public lemma compact_away (p : IsCompact E) (u : ∀ x ∈ E, ∃ T ∈ 𝓝 x, away c L B T) :
    away c L B E := by
  refine p.induction_on (p:=away c L B) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,Eventually.of_forall fun _ _ m ↦ (notMem_empty _ m).elim⟩
  · rintro _ _ h ⟨δ,d,y⟩
    exact ⟨δ,d,y.mono fun _ a _ m ↦ a _ (h m)⟩
  · rintro _ _ ⟨δ,d,y⟩ ⟨ε,e,z⟩
    refine ⟨min δ ε,lt_min d e,?_⟩
    filter_upwards [y,z] with n v w x h t
    exact h.elim (fun m ↦ v x m (lt_min_iff.mp t).1) (fun m ↦ w x m (lt_min_iff.mp t).2)
  intro x m
  obtain ⟨T,j,h⟩ := u x m
  exact ⟨T,mem_nhdsWithin_of_mem_nhds j,h⟩

/-- The outer radius is independent of the inner radius. This statement
applies to every sufficiently late return, without arithmetic restrictions
on its length or any prescribed renormalization level. -/
public theorem annulus (u : c ∉ attracting) (f : ¬Ample c) (l : 0 < L) (b : 1 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → away c L B (closedBall c δ \ ball c r) := by
  obtain ⟨δ,d,h⟩ := cost_near f u (show 0 < 2*B*(2*L) by positivity)
  refine ⟨δ,d,fun r e ↦ compact_away
    ((isCompact_closedBall _ _).inter_right isOpen_ball.isClosed_compl) ?_⟩
  intro x y
  have v := not_lt.mp (show ¬dist x c < r from y.2)
  rw [dist_comm] at v
  exact local_away u l b (fun V t ↦ h V (t.symm ▸ y.1)) (e.trans_le v)

end Terminal

end
end MandelbrotArea.Periods.Surgery
