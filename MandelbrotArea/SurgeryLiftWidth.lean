module

public import MandelbrotArea.SurgeryTraceChart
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
# A terminal contact or an exact loss of available width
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


public structure Passage (c : ℂ) (q : ℕ) (S : Set ℂ) (m : ℕ)
    (K : Set ℂ) (L : ℝ) (E : Set ℂ)  : Prop extends Trace c q S m E where
  parameters : E ⊆ K
  width : ∀ x ∈ E, ball x (dist c x/L) ⊆ K

public theorem lift_width (a : Perturb.Fixed c q U S η) (l : 0 < L) (v : 0 < m*q)
    (b : closedBall 0 ‖point c 0 (m*q)‖ ⊆ U) (o : IsOpen K) (h : c ∈ K)
    (w : K ⊆ ball c η) :
    ∃ E, Passage c q S m K L E ∧
      ∃ x ∈ E, point x 0 (m*q) = 0 ∨ ∃ z ∈ Kᶜ, dist c x = L * dist x z := by
  have e := a.positive
  have u : Kᶜ.Nonempty := by
    refine ⟨(η:ℂ)+c,fun y ↦ ?_⟩
    have d := mem_ball.mp (w y)
    rw [dist_eq_norm,add_sub_cancel_right,Complex.norm_real,Real.norm_of_nonneg e.le] at d
    exact d.false
  have d := wide_inside l h
  have k := (d.trans w).trans ball_subset_closedBall
  obtain ⟨E,t,s,x,y,g⟩ := follows a v b wide_open
    ((isCompact_closedBall _ _).of_isClosed_subset isClosed_closure k)
    (wide_start l o h u) (d.trans w)
  exact ⟨E,⟨t,s.trans d,fun _ z ↦ wide_disk l (s z)⟩,x,y,
    g.imp_right (wide_contact o u)⟩

public theorem cross_width (a : Perturb.Fixed c q U S η) (p : 1 < q)
    (u : c ∉ attracting) (l : 0 < L) (b : 1 ≤ B)
    (j : ∀ V : ↑components, q ∣ period V → 2*B*L < dist c (central V).val * jac V)
    (v : 0 < m) (k : closedBall 0 ‖point c 0 (m*q)‖ ⊆ U) (o : IsOpen K)
    (h : c ∈ K) (w : K ⊆ ball c η) (y : ∀ z ∈ K, ‖dyn z (m*q)‖ ≤ B) :
    ∃ E, Passage c q S m K L E ∧ (∀ x ∈ E, point x 0 (m*q) ≠ 0) ∧
      ∃ x ∈ E, ∃ z ∈ Kᶜ, dist c x = L * dist x z := by
  obtain ⟨E,t,x,d,r⟩ := lift_width a l (Nat.mul_pos v (by omega : 0 < q)) k o h w
  have e (x) (d : x ∈ E) : point x 0 (m*q) ≠ 0 := by
    intro g
    obtain ⟨_,V,_,r,_,j₀,_⟩ := t.toTrace.chart a u l b p v d
      (w (t.parameters d)) g (fun _ m ↦ y _ (t.width x d m))
    exact (j V r).not_ge j₀
  exact ⟨E,t,e,x,d,r.resolve_left (e x d)⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
