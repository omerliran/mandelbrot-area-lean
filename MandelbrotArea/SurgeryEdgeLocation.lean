module

public import MandelbrotArea.SurgeryEdgeTangent
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Centers of controlled period beside every nearest boundary point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Edge

open Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


public theorem location (s : c ∉ attracting) (e : radius H = dist (central H).val c)
    (p : 0 < ε) (q : ε < 1) :
    ∃ G : ↑components, G ≠ H ∧ dist c (central G).val ≤ ε * radius H ∧
      period G * ε ≤ (10^14:ℝ)*period H := by
  let τ := ε/100000000500
  obtain ⟨z,t,u,w⟩ := access (show 0 < τ by unfold τ; positivity)
    (by unfold τ; linarith only [q]) e
  obtain ⟨G,v,y⟩ := Double.location (G:=H) s t
  rw [w] at v
  have d : dist c (central G).val ≤ ε * radius H := by
    unfold τ at v
    linarith only [v]
  refine ⟨G,?_,d,?_⟩
  · rintro rfl
    rw [dist_comm,← e] at d
    exact d.not_gt (mul_lt_of_lt_one_left (pos G) q)
  unfold τ at u
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (period G)),y,
    Nat.cast_nonneg (α:=ℝ) (period H)]

public theorem next_center (H : ↑components) (p : 0 < ε) (q : ε < 1) :
    ∃ G : ↑components, G ≠ H ∧ radius G ≤ ε * radius H ∧
      dist (central H).val (central G).val ≤ (1+ε)*radius H ∧
      period G * ε ≤ (10^14:ℝ)*period H := by
  obtain ⟨c,h,e⟩ := ReturnRatio.nearest (central H)
  have s := outside h
  obtain ⟨G,y,d,b⟩ := location s (H:=H) e p q
  have a : radius H = dist (central H).val c := e
  refine ⟨G,y,(off s G).trans ((dist_comm _ _).trans_le d),?_,b⟩
  linarith only [a,d,dist_triangle (central H).val c (central G).val]

public theorem jacobian (H : ↑components) (p : 0 < ε) (q : ε < 1) :
    ∃ G : ↑components, G ≠ H ∧ jac H ≤ 4*ε*jac G ∧
      dist (central H).val (central G).val * jac H ≤ 1+ε ∧
      period G * ε ≤ (10^14:ℝ)*period H := by
  obtain ⟨G,y,w,d,b⟩ := next_center H p q
  refine ⟨G,y,?_,?_,b⟩
  · apply le_of_mul_le_mul_left _ (pos H)
    linarith only [(scales H).2,(scales G).1,mul_le_mul_of_nonneg_right w (jac_pos G).le]
  linarith only [mul_le_mul_of_nonneg_right d (jac_pos H).le,
    mul_le_mul_of_nonneg_left (scales H).2 (by positivity : 0 ≤ 1+ε)]

end Edge

end
end MandelbrotArea.Periods.Surgery
