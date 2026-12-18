module

public import MandelbrotArea.SurgeryHorizonPeriod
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
# A criterion using only positions and periods of nearby centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Horizon

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}


open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}
open Crowd
variable {H : ↑components} {D : ℝ}

/-- The weighted sum is local. The larger disk is used only for its earliest period. -/
public structure Local (c : ℂ) (n : ℕ) (D L B : ℝ) : Prop where
  positive : 0 < D
  large : 1 ≤ B
  wide : 4 ≤ L
  charge : total c n D (Circuit.near c n (2*(L*D))) ≤ B
  early : ∃ F : ↑components, First c (L*D) F ∧ period F ≤ n ∧
    (1+Real.log (period F))*times n F ≤ L*B

public theorem Local.geometry (d : Local c n D L B) (u : c ∉ attracting) :
    Geometry c n D L (6002*B) := by
  obtain ⟨F,g,v,y⟩ := d.early
  refine ⟨d.positive,d.wide,by linarith only [d.large],by linarith only [d.charge,d.large],
    fun G _ _ z w h ↦ ?_⟩
  have p := mul_pos (lt_of_lt_of_le (by norm_num) d.wide) d.positive
  linarith only [g.charge u p w h v,y]

public theorem contact (u : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (h : period H ≤ n) (b : Real.log (((n:ℝ)+1)^3*C) ≤ L*(A*times n H))
    (d : Local c n (dist c (central H).val) L (A*times n H)) :
    dist c (central H).val * jac H ≤ C * Real.exp (529*(6002*A)) := by
  have y := d.geometry u
  rw [← mul_assoc (6002:ℝ)] at y
  refine Crowd.contact u a l h ?_ y
  have t : 0 < L := by linarith only [d.wide]
  linarith only [b,mul_le_mul_of_nonneg_left d.large t.le,t]

public theorem chart (u : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (h : period H ≤ n) (b : Real.log (((n:ℝ)+1)^3*C) ≤ L*(A*times n H))
    (d : Local c n (dist c (central H).val) L (A*times n H)) :
    Distortion.Chart c H (1/(4*(C*Real.exp (529*(6002*A))))) (16*π) :=
  chart_at_center u (mul_pos (one_pos.trans_le a) (Real.exp_pos _)) (contact u a l h b d)

end Horizon

end
end MandelbrotArea.Periods.Surgery
