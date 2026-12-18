module

public import MandelbrotArea.SurgeryTangentLocation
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
# The ray toward a prescribed parameter and a first contact with the component boundary
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Cone

open Edge Tangent Visits ReturnRatio ReturnJet
open scoped Classical ComplexConjugate
variable {H G : ↑components} {D d α : ℝ}

@[expose] public def along (H : ↑components) (z : ℂ) (t : ℝ) :=
  (central H).val + (t:ℂ)*z

@[expose] public def insideRadius (H : ↑components) (z : ℂ) (t : ℝ) :=
  infDist (along H z t) H.valᶜ

public lemma start (H : ↑components) (z : ℂ) : along H z 0 = (central H).val := by
  simp [along]

public lemma initial (H : ↑components) (z : ℂ) : insideRadius H z 0 = Edge.radius H := by
  rw [insideRadius,start,Edge.radius,exact_disk,central_spec]

public lemma distance (H : ↑components) (w : ‖z‖ = 1) (l : s ≤ t) :
    dist (along H z t) (along H z s) = t-s := by
  rw [dist_eq_norm,along,along,add_sub_add_left_eq_sub,← sub_mul,norm_mul,w,mul_one,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr l)]

public lemma direction (s : c ∉ attracting) (H : ↑components) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ along H z (dist c (central H).val) = c := by
  let r := dist c (central H).val
  have a : 0 < r := center_dist_pos s H
  refine ⟨(c-(central H).val) / (r:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg a.le,← dist_eq_norm]
    exact div_self a.ne'
  rw [along,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr a.ne')]
  ring

public lemma radius_continuous (H : ↑components) (z : ℂ) :
    Continuous (insideRadius H z) := by
  have a : Continuous (along H z) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact (continuous_infDist_pt _).comp a

end Cone

end
end MandelbrotArea.Periods.Surgery
