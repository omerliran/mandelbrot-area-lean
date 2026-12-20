module

public import MandelbrotArea.SurgeryRootFloorStraightPassage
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
# Ruling out near identity beside a cluster of early visits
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


/-- Move a short distance towards zero to avoid the entire initial
orbit, even if arbitrarily many of its points lie close to y. -/
public theorem radial_no_return (p : 0 < δ) (v : δ ≤ 1) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c y : ℂ} {t : ℕ}, 0 < ‖y‖ →
      (∀ i < t, ‖y‖ ≤ ‖critical i c‖) →
      ¬ WideFlat.Return c y (t+1) (δ*‖y‖) ε := by
  let α := δ/1000000000
  have a : 0 < α := by unfold α; positivity
  have d : 1000000000*α = δ := by unfold α; ring
  have b : 0 ≤ 1-4*α := by linarith only [d,v]
  obtain ⟨ε,e,H⟩ := no_return (1/α)
  refine ⟨ε/1000000000,by positivity,?_⟩
  rintro c y t u h ⟨k,q,l,A⟩
  let x := (1-4*α) • y
  have X : ‖x‖ = (1-4*α)*‖y‖ := by
    unfold x
    rw [norm_smul,Real.norm_of_nonneg b]
  have Y : dist x y = 4*α*‖y‖ := by
    rw [dist_comm,dist_eq_norm,show y-x = (4*α) • y by
      unfold x; rw [sub_smul,one_smul,sub_sub_cancel]]
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  have j : ‖x‖ ≤ ‖y‖ := X.trans_le (mul_le_of_le_one_left u.le (by linarith only [a]))
  have o := mul_pos a u
  apply H o (t:=t) (y:=x) (c:=c) (straight_passage ?_ ?_ ?_ ?_)
  · refine ⟨k,q,l,?_⟩
    intro w f
    have m := A w (mem_closedBall.mpr (by
      rw [← d]
      linarith only [Y,mem_closedBall.mp f,dist_triangle w x y,o]))
    rw [← d] at m
    linarith only [m]
  · rwa [← mul_assoc,one_div,inv_mul_cancel₀ a.ne',one_mul]
  · intro i z
    linarith only [h i z,X,norm_nonneg x]
  · intro i z
    rw [dist_eq_norm]
    linarith only [h i z,X,norm_le_norm_sub_add (critical i c) x]
  intro i z _ _ f
  linarith only [f,h i z,j,o]

end
end MandelbrotArea.Periods.Surgery.RootFloor
