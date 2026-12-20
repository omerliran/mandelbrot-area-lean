module

public import MandelbrotArea.SurgeryRootFloorNoReturn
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
# Allowing separated early visits inside the terminal radius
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

/-- Early visits inside the terminal radius are allowed when their
values are separated in pairs. Repetitions of a value count only once. -/
public theorem straight_passage (b : ‖y‖ ≤ B*r)
    (h : ∀ i < t, 4*r ≤ ‖critical i c‖)
    (e : ∀ i < t, 4*r ≤ dist (critical i c) y)
    (j : ∀ i < t, ∀ k < t, ‖critical i c‖+2*r < ‖y‖ →
      ‖critical k c‖+2*r < ‖y‖ → dist (critical i c) (critical k c) < 2*r →
      critical i c = critical k c) :
    Passage c y t r B := by
  let U := (fun u : ℝ ↦ u • y) '' Icc (0:ℝ) 1
  have a : IsPreconnected U := isPreconnected_Icc.image _ (by fun_prop)
  refine ⟨h,e,U,a,⟨1,right_mem_Icc.mpr zero_le_one,one_smul _ _⟩,
    ⟨0,left_mem_Icc.mpr zero_le_one,zero_smul _ _⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have m : ‖u • y‖ + dist (u • y) y = ‖y‖ := by
    rw [dist_comm,dist_eq_norm,show y-u • y = (1-u) • y by rw [sub_smul,one_smul],
      norm_smul,norm_smul,Real.norm_of_nonneg hu.1,Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
    ring
  have v (i : ℕ) (l : i < t) (k : dist (critical i c) (u • y) < r) :
      ‖critical i c‖+2*r < ‖y‖ := by
    have s := dist_triangle (critical i c) (u • y) 0
    rw [dist_zero_right,dist_zero_right] at s
    linarith only [k,s,e i l,m,dist_triangle (critical i c) (u • y) y]
  refine ⟨by linarith only [m,b,dist_nonneg (x:=u • y) (y:=y)],?_⟩
  by_cases w : ∃ i < t, dist (critical i c) (u • y) < r
  · obtain ⟨i,l,k⟩ := w
    refine ⟨critical i c,?_⟩
    intro n o
    rcases lt_or_ge (dist (critical n c) (u • y)) r with x|x
    · exact Or.inl (j n o i l (v n o x) (v i l k)
        (by linarith only [k,x,dist_triangle_right (critical n c) (critical i c) (u • y)]))
    exact Or.inr x
  exact ⟨0,fun i l ↦ Or.inr (le_of_not_gt fun x ↦ w ⟨i,l,x⟩)⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
