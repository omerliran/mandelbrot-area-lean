module

public import MandelbrotArea.SurgeryRootFloorTransported
public import MandelbrotArea.RimReturnPlaneDuoSubsequent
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
# Derivative floors without an elapsed time condition
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap
open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit.Separator.WeakReturn
variable {ε T S K : ℝ}

open ReturnJet.Reciprocal.Translation
variable {η θ : ℝ}


open FlightWindow FlightPressure.Chart.Plane.Exchange.Duration.Duo
open FlightPressure.Chart.Plane.Punctured
variable {ν α : ℝ} {h l q : ℕ}

/-- A definite fraction of the mass after j forces a derivative
lower bound at *every* close earlier visit, without coverage. -/
public theorem before_mass (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (p : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ} {k i j : ℕ}, InfiniteReturns c → Shielded c k B →
      i ≤ j → j ≤ k → η ≤ ‖dyn c (j+1)‖ → ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      α*weights c k ≤ weights c k-weights c j →
      η*α/2 ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨d,v,H⟩ := matched_mass b t g (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨d,v,?_⟩
  intro c k i j s h u l X Y Z w
  have Q := (H s h l X Y Z (k-j) (by omega)).2
  rw [Nat.sub_add_cancel l] at Q
  have K := mul_le_mul_of_nonneg_left
    ((sub_le_self (weights c (k-j+i)) (weights_pos c i).le).trans
      (weights_mono c (by omega : k-j+i ≤ k))) (norm_nonneg (dyn c (i+1)))
  have L := mul_le_mul X w (mul_pos p (weights_pos _ _)).le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (weights_pos c k)
  linarith only [(abs_le.mp Q).1,K,L]

/-- A large partial sum at or after j gives the same derivative
lower bound if coverage fails. No time margin is required. -/
public theorem before_peak (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (g : 0 < η) (p : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B →
      i ≤ j → j ≤ k → η ≤ ‖dyn c (j+1)‖ → ‖critical i c‖ ≤ T*‖critical k c‖ →
      ‖critical j c‖ ≤ T*‖critical k c‖ →
      dist (critical i c) (critical j c) ≤ δ*‖critical k c‖ →
      (∃ l : ℕ, j ≤ l ∧ l ≤ k ∧ α*weights c k ≤ ‖partialSum c (l+1)‖) →
      η*α/2 ≤ ‖dyn c (i+1)‖ := by
  obtain ⟨d,v,H⟩ := transported s f b t g (show 0 < η*α/2 by positivity)
  refine ⟨d,v,?_⟩
  rintro k i j h u l X I Y Z ⟨m,y,z,w⟩
  have Q := H h (u.trans l) l X I Y Z (m-j) (by omega)
  rw [Nat.sub_add_cancel y,norm_sub_rev] at Q
  have G := (norm_sub_norm_le _ _).trans Q
  rw [norm_mul,norm_mul] at G
  have K := mul_le_mul_of_nonneg_left
    (partialSum_le (a:=c) (by omega : m-j+i+1 ≤ k+1)) (norm_nonneg (dyn c (i+1)))
  have L := mul_le_mul X w (mul_pos p (weights_pos _ _)).le (norm_nonneg _)
  apply le_of_mul_le_mul_right _ (weights_pos c k)
  linarith only [G,K,L]

end
end MandelbrotArea.Periods.Surgery.RootFloor
