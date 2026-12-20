module

public import MandelbrotArea.SurgeryRootFloorPassageLink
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
# A marked inverse bound for any bounded set of targets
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

public theorem outer_mark (b : ℕ) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c y : ℂ} {r R : ℝ} {f : ℂ → ℂ} {n t : ℕ},
      c ∉ attracting → 0 < r → (∀ i < t, 4*r ≤ ‖critical i c‖) →
      n+1 ≤ b*t → ‖y‖ ≤ B*r → 16*R ≤ r →
      Expansion.Pullback c y n R f → dist (f 0) c ≤ r^2 → ‖deriv f 0‖ ≤ C*r^2 := by
  obtain ⟨C,o,h⟩ := marked_size b
  have V := zero_lt_one.trans_le Span.scale_one
  let A := 4+4*scaleCost*(B+1)^2
  have T : 4 ≤ A := le_add_of_nonneg_right (by positivity)
  refine ⟨max C A,o.trans (le_max_left _ _),?_⟩
  intro c y r R f n t s p H a j e F m
  rcases le_or_gt ‖y‖ (3*r) with u|u
  · exact (h s p H a u e F m).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sq_nonneg r))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg r))
  have Q : Univalent.Sheet f := ⟨F.ana,F.inj⟩
  by_cases k : c ∈ f '' Renorm.disk
  · obtain ⟨z,l,d⟩ := k
    have W := (coord_at F l).1
    rw [d,← critical_eq,mem_ball,dist_eq_norm] at W
    have J : ‖critical n c‖ ≤ (B+1)*r := by
      linarith only [p,j,W,e,norm_le_norm_sub_add (critical n c) y]
    obtain ⟨x,⟨i,g,q⟩,D⟩ := first_root s n
    have y₀ := Q.quarter (marked_omits F (by linarith only [p,u,e]) g q)
    rw [dist_comm x c] at D
    unfold A
    linarith only [D,m,y₀,dist_triangle (f 0) c x,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) J 2) V.le]
  linarith only [m,Q.quarter k,mul_le_mul_of_nonneg_right T (sq_nonneg r)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
