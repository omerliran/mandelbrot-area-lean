module

public import MandelbrotArea.SurgeryInducedRadius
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
# A period independent lower bound at close returns
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

public lemma track_of_level (d : Level c q S W) (s : NoShort c (n*q)) :
    Track c q S W n := by
  refine ⟨d.restriction,d.pos,fun i _ ↦ ?_,s⟩
  rw [phase]
  exact ⟨_,d.multiple i 0,rfl⟩

public lemma Track.return (h : Track c q S W n) (p : 0 < r) (a : ball 0 r ⊆ S)
    (u : ‖point c 0 (n*q)‖ ≤ r/4) :
    1 ≤ 8*((n:ℝ)+1)^Optimal.exponent*‖dyn c (n*q)‖ := by
  obtain ⟨P⟩ := value_coordinates h.proper h.positive
  have l := P.radius_lower (sq_pos_of_pos p) (critical_ball c p a)
  have v : dist (critical (n*q) c) c ≤ P.rad c/8 := by
    rw [phase,quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    linarith only [l,pow_le_pow_left₀ (norm_nonneg _) u 2,sq_nonneg r]
  have t := P.nearby h.initial v
  have y := h.bound P
  unfold theta at y
  rw [← mul_div_assoc,le_div_iff₀ (P.positive (h.inside _ le_rfl)),one_mul] at y
  have g := t.trans y
  apply le_of_mul_le_mul_right _ (P.positive h.initial)
  linarith only [g]

public theorem returns (d : Level c q S W) (s : NoShort c (n*q))
    (p : 0 < r) (a : ball 0 r ⊆ S) (u : ‖point c 0 (n*q)‖ ≤ r/4) :
    1 ≤ 8*((n:ℝ)+1)^Optimal.exponent*‖dyn c (n*q)‖ :=
  (track_of_level d s).return p a u

end Induced

end
end MandelbrotArea.Periods.Surgery
