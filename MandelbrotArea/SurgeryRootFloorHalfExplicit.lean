module

public import MandelbrotArea.SurgeryRootFloorContactFailure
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
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# An explicit time-weighted bound for a failed visit in the first half
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

/-- The loss in the weighted derivative can be made explicit,
independently of the prescribed radius for the earlier failure. -/
public theorem half_explicit (p : 0 < δ) (v : δ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → (∀ i < n, ‖y‖ ≤ ‖critical i c‖) →
      Unprotected c y (γ*‖y‖) n →
      ∃ i : ℕ, 2*i ≤ n ∧ Unprotected c y (δ*‖y‖) i ∧ timed c i ≤ 516*timed c n := by
  let α := 1/(256*scaleCost)*δ
  have a := zero_lt_one.trans_le Span.scale_one
  have b : 1/(256*scaleCost) ≤ 1/4 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [Span.scale_one])
  have u : 0 < α := by unfold α; positivity
  have e : α ≤ δ/4 := by
    unfold α
    linarith only [mul_le_mul_of_nonneg_right b p.le]
  obtain ⟨γ,q,j,Y⟩ := force_pair u (by linarith only [v,e])
  refine ⟨γ,q,by linarith only [e,j,p],?_⟩
  intro c y n s r h F
  have R := F.positive
  obtain ⟨l,k,H,M⟩ := Y s r (t:=n/2+1) (fun i t ↦ h i (by omega)) F.1.le F.2
  obtain ⟨o,f,_,G,d,X,g,x,T⟩ := pair_membership.mp H
  refine ⟨k,by omega,contact_failure s r (fun i t ↦ h i (t.trans_le o)) v ?_ ?_ T,M⟩
  · linarith only [G,X,T.interior,F.1,mul_le_mul_of_nonneg_right j r.le,
      mul_le_mul_of_nonneg_right e r.le,mul_pos p r,
      dist_triangle (critical k c) (critical l c) y,
      dist_triangle (critical l c) (critical n c) y]
  rw [← mul_assoc]
  exact X.trans (mul_le_mul_of_nonneg_right (half_le_self u.le) r.le)

end
end MandelbrotArea.Periods.Surgery.RootFloor
