module

public import MandelbrotArea.SurgeryRootFloorBlockExtension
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
# Extending a protected interval by any fixed factor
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


/-- Doubling the length of the protected interval costs a uniform
loss of relative radius, independent of the number of close visits. -/
public theorem protected_double (p : 0 < δ) (v : δ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {t n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → t ≤ n → n ≤ 2*t →
      (∀ i < n, ‖y‖ ≤ ‖critical i c‖) → Protected c y t (δ*‖y‖) →
      dist (critical n c) y ≤ γ*‖y‖ →
      Backward.Inverse c (critical n c) c n (γ*‖y‖) := by
  obtain ⟨α,a,u,H⟩ := protected_free p v
  obtain ⟨ε,e,G⟩ := radial_no_return a (u.trans v)
  obtain ⟨β,b,w,W⟩ := block_extension e
  refine ⟨β*α,mul_pos b a,(mul_le_of_le_one_left a.le w).trans u,?_⟩
  intro c y t n s r I J h f
  simp only [mul_assoc β]
  exact W s (mul_pos a r) J (H s r h f) (G r (fun i l ↦ h i (l.trans_le I)))

/-- Push protection through any fixed number of doublings. -/
public theorem protected_reach (m : ℕ) (p : 0 < δ) (v : δ ≤ 1) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ δ ∧ ∀ {c y : ℂ} {t n : ℕ},
      c ∉ attracting → 0 < ‖y‖ → n < 2^m*t →
      (∀ i < n, ‖y‖ ≤ ‖critical i c‖) → Protected c y t (δ*‖y‖) →
      dist (critical n c) y < γ*‖y‖ →
      Backward.Inverse c (critical n c) c n (γ*‖y‖) := by
  induction m with
  | zero =>
    refine ⟨δ,p,le_rfl,?_⟩
    intro c y t n _ _ I _ f
    rw [pow_zero,one_mul] at I
    exact f n I
  | succ m ih =>
    obtain ⟨α,u,q,A⟩ := ih
    obtain ⟨β,b,a,B⟩ := protected_double u (q.trans v)
    refine ⟨β,b,a.trans q,?_⟩
    intro c y t n s r I h f g
    rw [pow_succ',mul_assoc] at I
    rcases lt_or_ge n (2^m*t) with l|l
    · have F := mul_le_mul_of_nonneg_right a r.le
      exact inverse_reduce (A s r l h f (g.trans_le F)) (mul_pos b r) F
    apply B s r l I.le h _ g.le
    exact fun i z ↦ A s r z (fun j w ↦ h j (w.trans_le (z.le.trans l))) f

end
end MandelbrotArea.Periods.Surgery.RootFloor
