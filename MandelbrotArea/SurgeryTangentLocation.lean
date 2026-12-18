module

public import MandelbrotArea.SurgeryTangentDisk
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
# Center localization from any interior tangent disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Tangent

open Edge Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}


public theorem location (s : c ∉ attracting) (p : 0 < R) (h : ball x R ⊆ H.val)
    (e : dist x c = R) (t : 0 < ε) (v : ε ≤ 1) :
    ∃ G : ↑components, dist c (central G).val ≤ ε * R ∧
      period G * ε * depth H x ≤ (10^14:ℝ)*period H := by
  let τ := ε/100000000500
  have a : 0 < τ := by unfold τ; positivity
  have b : τ ≤ 1 := by unfold τ; linarith only [v]
  obtain ⟨y,d,f⟩ := Edge.segment x c a.le b
  rw [e] at f d
  have l : dist y x < R := by linarith only [f,mul_pos a p]
  have j := h (mem_ball.mpr l)
  have u := depth_pos j
  have w : τ * depth H x ≤ 2 * depth H y := by
    apply le_of_mul_le_mul_left _ p
    have k := (disk h l).1
    rw [f] at k
    linarith only [k,mul_pos (mul_pos a p) u]
  obtain ⟨G,m,k⟩ := Double.location (G:=H) s (inside j).1
  rw [(inside j).2,d] at m
  refine ⟨G,?_,?_⟩
  · unfold τ at m
    linarith only [m]
  unfold τ depth at w
  unfold depth
  linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) (period G)),k,
    Nat.cast_nonneg (α:=ℝ) (period H)]

end Tangent

end
end MandelbrotArea.Periods.Surgery
