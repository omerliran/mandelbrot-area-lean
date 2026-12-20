module

public import MandelbrotArea.SurgeryRootFloorOuterMark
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
# Pulling back a small connected set along the inverse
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
/-- On any available inverse of a fixed relative radius, shrinking
the target makes the whole pullback through the mark small. -/
public theorem outer_uniform (b : ℕ) (B : ℝ) (o : 0 < δ) (v : 16*δ ≤ 1) (e : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {c x y : ℂ} {r : ℝ} {n t : ℕ} {S : Set ℂ},
      c ∉ attracting → 0 < r → (∀ i < t, 4*r ≤ ‖critical i c‖) →
      n+1 ≤ b*t → ‖y‖ ≤ B*r →
      Backward.Inverse c y x n (δ*r) → dist x c ≤ r^2 →
      IsPreconnected S → x ∈ S → MapsTo ((quad c)^[n]) S (ball y (τ*r)) →
      ∀ z ∈ S, dist z x < η*r^2 := by
  obtain ⟨C,u,V⟩ := outer_mark b B
  have P := zero_lt_one.trans_le u
  let α := min (1/2) (η/(4*C))
  have p : 0 < α := by unfold α; positivity
  have w : 4*C*α ≤ η := (le_div_iff₀' (by positivity : 0 < 4*C)).mp (min_le_right ..)
  refine ⟨δ*α,mul_pos o p,?_⟩
  rintro c x y r n t S s a H I g ⟨f,F,rfl⟩ d Y X L z Z
  have h := V s a H I g (by linarith only [mul_le_mul_of_nonneg_right v a.le]) F d
  rw [mul_right_comm δ] at L
  have j := connected_growth F (show α ≤ 1/2 from min_le_left ..) Y L X Z
  linarith only [j,mul_le_mul_of_nonneg_right h p.le,mul_le_mul_of_nonneg_right w (sq_nonneg r)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
