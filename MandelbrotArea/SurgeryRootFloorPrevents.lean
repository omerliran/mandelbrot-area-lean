module

public import MandelbrotArea.SurgeryRootFloorProtectedHit
public import MandelbrotArea.SurgeryRootFloorOlderHit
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
# Excluding protected contacts under a score bound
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

/-- With no low-score component, a short contact cannot occur at
a protected order near the target. The test on the derivative is
only at the endpoint of the contact. -/
@[expose] public def Prevents (c y : ℂ) (n : ℕ) (K δ α : ℝ) : Prop :=
  ∀ {l k : ℕ} {d : ℝ} {g : ℂ → ℂ} {z : ℂ}, l ≤ n →
    ‖y‖*‖dyn c l‖ ≤ K → dist (critical k c) y ≤ 2*(α*‖y‖) →
    d ≤ α*‖y‖ → Hit c l k d g z →
    ¬ Backward.Inverse c (critical k c) c k (δ*‖y‖)

public theorem prevent_hits (b : ℕ) (K : ℝ) (u : 0 < δ) (v : δ ≤ 1/4) :
    ∃ α D : ℝ, 0 < α ∧ α ≤ δ/2 ∧ 0 < D ∧
      ∀ {c y : ℂ} {t n : ℕ}, c ∉ attracting → 0 < ‖y‖ →
        n+1 ≤ b*t → (∀ i < t, ‖y‖ ≤ ‖critical i c‖) → MissesScore c t n D →
        Prevents c y n K δ α := by
  obtain ⟨α,D,x,j,p,H⟩ := protected_hit b K u
  refine ⟨α,D,x,j,p,?_⟩
  intro c y t n s r I h f l k d g z o L a y₁ G F
  have i := mul_le_mul_of_nonneg_right j r.le
  have w := mul_le_mul_of_nonneg_right v r.le
  have A : δ*‖y‖ ≤ ‖critical k c‖ := by
    have U := norm_le_norm_sub_add y (critical k c)
    rw [dist_comm,dist_eq_norm] at a
    linarith only [i,w,a,U,r]
  have B : ‖critical k c‖ ≤ 2*‖y‖ := by
    rw [dist_eq_norm] at a
    linarith only [i,w,a,norm_le_norm_sub_add (critical k c) y,r]
  obtain ⟨V,m,q,E⟩ := H s r (by omega) h L G y₁ A B F
  exact (f V m (by omega)).not_ge E

end
end MandelbrotArea.Periods.Surgery.RootFloor
