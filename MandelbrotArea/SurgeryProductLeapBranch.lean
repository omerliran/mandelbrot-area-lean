module

public import MandelbrotArea.SurgeryProductLeapInverse
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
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
# Expansion at comparable values isolates the nearest root
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductLeap

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct
open ProductPath
open OptimalProduct
open ProductCopy

public theorem branch (s : c ∉ attracting) (b : 32 ≤ B) (l : j < n)
    (h : Backward.Inverse c (critical j c) c j (16*B^2*‖critical j c‖)) :
    ∃ d, Rescaling.Branch c n j B d ∧ d*‖dyn c j‖ = 4*B*‖critical j c‖ := by
  have w : 0 < B := by linarith only [b]
  have p := norm_pos_iff.mpr (LocalSize.no_zero s j)
  have o := norm_pos_iff.mpr (no_short_of_out s j).nonzero
  let d := 4*B*‖critical j c‖ / ‖dyn c j‖
  have t : d*‖dyn c j‖ = 4*B*‖critical j c‖ := div_mul_cancel₀ _ o.ne'
  have Y : deriv ((quad c)^[j]) c = dyn c j := by rw [(state _ _ _).2.deriv];rfl
  refine ⟨d,⟨by unfold d; positivity,b,l,?_,?_⟩,t⟩
  · apply Cascade.image_disk _ h
    rw [Y,mul_assoc 4, mul_assoc B,t]
    exact le_of_eq (by ring)
  rw [critical_eq] at h
  have q : 8*‖(quad c)^[j] c‖ < 16*B^2*‖(quad c)^[j] c‖ := by
    rw [← critical_eq]
    exact mul_lt_mul_of_pos_right (by nlinarith only [b]) p
  obtain ⟨x,e,u⟩ := InnerBridge.zero h q
  rw [Y,← critical_eq,dist_comm] at u
  refine ⟨x,e,?_⟩
  apply lt_of_mul_lt_mul_right _ o.le
  linarith only [mul_le_mul_of_nonneg_left u w.le,t,mul_pos w p]

end ProductLeap

end
end MandelbrotArea.Periods.Surgery
