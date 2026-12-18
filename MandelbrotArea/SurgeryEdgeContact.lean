module

public import MandelbrotArea.SurgeryEdgeCount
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
# Coverage from the mass at a single inradius, including the forced nearby centers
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


@[expose] public def localCenters (n : ℕ) (H : ↑components) :=
  Circuit.near (central H).val n (2*radius H)

public theorem contact (s : c ∉ attracting) (a : 1 ≤ C) (l : Low c C n)
    (m : 0 ≤ M) (h : period H ≤ n) (v : dist c (central H).val ≤ R)
    (k : Layer.remainder c C n R H (localCenters n H) ≤ M * Layer.mass n (localCenters n H)) :
    dist c (central H).val * jac H ≤ 4*Real.exp (2*M) + C*Real.exp M := by
  rcases le_total (dist c (central H).val * jac H) (4 * Real.exp (2*M)) with u|u
  · exact u.trans (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans a) (Real.exp_pos _).le))
  exact ((packet s m h v u).contact s a l h v m k).trans (le_add_of_nonneg_left (by positivity))

public theorem coverage (s : c ∉ attracting) (a : 1 ≤ C) (m : 0 ≤ M)
    (b : ∃ᶠ n in atTop, Low c C n ∧ ∃ H, Cluster.Nearest c n H ∧ ∃ R,
      dist c (central H).val ≤ R ∧
      Layer.remainder c C n R H (localCenters n H) ≤ M * Layer.mass n (localCenters n H)) :
    Ample c := by
  have p := one_pos.trans_le a
  apply Cluster.nearest_coverage s (show 0 < 4*Real.exp (2*M) + C*Real.exp M by positivity)
  apply b.mono
  rintro n ⟨l,H,h,R,v,k⟩
  exact ⟨H,h,contact s a l m h.1 v k⟩

end Edge

end
end MandelbrotArea.Periods.Surgery
