module

public import MandelbrotArea.SurgeryRootFloorNearZeroSize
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
# A uniform derivative bound at any inverse near the critical value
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

/-- An inverse through a point within r² of c has derivative
O(r²) in unit disk coordinates, even if the output disk includes
zero. The constant depends only on the number of time blocks. -/
public theorem marked_size (b : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c y : ℂ} {r R : ℝ} {f : ℂ → ℂ} {n t : ℕ},
      c ∉ attracting → 0 < r → (∀ i < t, 4*r ≤ ‖critical i c‖) →
      n+1 ≤ b*t → ‖y‖ ≤ 3*r → 16*R ≤ r →
      Expansion.Pullback c y n R f → dist (f 0) c ≤ r^2 → ‖deriv f 0‖ ≤ C*r^2 := by
  have V := zero_lt_one.trans_le Span.scale_one
  have Q : 0 ≤ (b:ℝ)^OrbitPower.exponent := by positivity
  let C := 8+64*scaleCost+4096*(b:ℝ)^OrbitPower.exponent
  have U : 1 ≤ C := by unfold C; linarith only [V,Q]
  refine ⟨C,U,?_⟩
  intro c y r R f n t s p H a o e F m
  have Z : 8*r^2 ≤ C*r^2 := mul_le_mul_of_nonneg_right
    (by unfold C;linarith only [V,Q]) (sq_nonneg r)
  have L : (64*scaleCost+8)*r^2 ≤ C*r^2 := mul_le_mul_of_nonneg_right
    (by unfold C;linarith only [Q]) (sq_nonneg r)
  by_cases k : ∃ z : ℂ, ‖z‖ ≤ 1/2 ∧ f z = c
  · obtain ⟨z,l,j⟩ := k
    have W := (coord_at F (mem_ball_zero_iff.mpr (by linarith only [l]) :
      z ∈ Renorm.disk)).1
    rw [j,← critical_eq,mem_ball,dist_eq_norm] at W
    have J : ‖critical n c‖ ≤ 4*r := by
      linarith only [norm_le_norm_sub_add (critical n c) y,o,e,W,p]
    rcases le_or_gt (4*‖critical n c‖) r with g|g
    · apply (near_zero_size s p H a g F (by linarith only [p,e]) l j).trans
      exact mul_le_mul_of_nonneg_right (by unfold C; linarith only [V]) (sq_nonneg r)
    have M : R ≤ ‖y‖ := by
      linarith only [e,W,g,norm_le_norm_sub_add (critical n c) y,p]
    obtain ⟨x,⟨i,h,q⟩,d⟩ := first_root s n
    have Y := (show Univalent.Sheet f from ⟨F.ana,F.inj⟩).quarter (marked_omits F M h q)
    have T := pow_le_pow_left₀ (norm_nonneg _) J 2
    rw [dist_comm x c] at d
    linarith only [Y,L,d,m,dist_triangle (f 0) c x,mul_le_mul_of_nonneg_left T V.le,sq_nonneg r]
  have D : c ∉ f '' ball 0 (1/2) := by
    rintro ⟨z,w,b₀⟩
    exact k ⟨z,(mem_ball_zero_iff.mp w).le,b₀⟩
  have B := koebe_quarter' (F.ana.mono
    (ball_subset_ball (show (1:ℝ)/2 ≤ 1 by norm_num)))
    (F.inj.mono (ball_subset_ball (by norm_num : (1:ℝ)/2 ≤ 1)))
  by_contra! v
  apply D
  apply B
  rw [mem_ball,dist_comm]
  linarith only [m,Z,v]

end
end MandelbrotArea.Periods.Surgery.RootFloor
