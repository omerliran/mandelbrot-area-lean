module

public import MandelbrotArea.SurgeryRootFloorShiftUnique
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
# Affine parameter responses on a full orbit
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open Renorm.Envelope Renorm.Expansion Renorm.Julia
variable {η θ ε T S K : ℝ} {q h l : ℕ} {I : Finset ℕ}

open SummableOrbit
variable {u b : ℕ → ℂ}

variable {Z : ℕ → ℂ} {t : ℤ}

variable {U W V : ℤ → ℂ} {G : ℤ → Set ℂ}

/-- Tangent vectors need not be chosen consistently. Uniform
bounds and inclusion in the next fiber suffice. -/
public structure Response (U : ℤ → ℂ) (G : ℤ → Set ℂ) (C : ℝ) : Prop where
  full : ∀ t, (G t).Nonempty
  bound : ∀ t, ∀ y ∈ G t, ‖y‖ ≤ C
  forward : ∀ t, ∀ y ∈ G t, 2*U t*y+1 ∈ G (t+1)

public lemma Response.propagate (H : Response U G C)
    (d : ∀ t, W t = 2*U t*W (t+1)) (a : x ∈ G t) (b : y ∈ G t) (n : ℕ) :
    ∃ v ∈ G (t+n), ∃ w ∈ G (t+n), W t*(x-y) = W (t+n)*(v-w) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,add_zero] using
      (show ∃ v ∈ G t, ∃ w ∈ G t, W t*(x-y) = W t*(v-w) from ⟨x,a,y,b,rfl⟩)
  | succ n ih =>
    obtain ⟨v,p,w,q,f⟩ := ih
    rw [Nat.cast_add_one,← add_assoc]
    refine ⟨_,H.forward _ _ p,_,H.forward _ _ q,?_⟩
    rw [f,d (t+n)]
    ring

public lemma Response.equal (H : Response U G C)
    (d : ∀ t, W t = 2*U t*W (t+1)) (r : Summable W)
    (a : x ∈ G t) (b : y ∈ G t) : W t*x = W t*y := by
  have p : Injective (fun n : ℕ ↦ t+(n:ℤ)) := by
    intro n m e
    simpa using e
  have K := ((r.comp_injective p).norm.tendsto_atTop_zero.mul_const (C+C))
  rw [zero_mul] at K
  apply sub_eq_zero.mp
  rw [← mul_sub]
  apply norm_le_zero_iff.mp
  refine le_of_tendsto_of_tendsto tendsto_const_nhds K (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨v,g,w,f,h⟩ := H.propagate d a b n
  rw [h,norm_mul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (H.bound _ _ g) (H.bound _ _ f))) (norm_nonneg _)

end
end MandelbrotArea.Periods.Surgery.RootFloor
