module

public import MandelbrotArea.SurgeryRootFloorFinalLinear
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
# Restarting a lifted orbit on a smaller disk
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

public lemma late_reciprocal (Ω : Source c k r R A B δ) (t : i+1 ≤ k)
    (u : ‖partialSum c (i+1)‖ ≤ S) (v : ‖partialSum c (i+1+1)‖ ≤ S)
    (z : x ∈ ball c (R/64/2)) :
    deriv ((quad c)^[i+1]) x ≠ 0 ∧ ‖(deriv ((quad c)^[i+1]) x)⁻¹‖ < 6*S ∧
      ‖(deriv ((quad c)^[i+1]) x)⁻¹‖ < 3*‖dyn c (i+1)‖⁻¹ := by
  rw [show R/64/2=R/128 by ring] at z
  have F := (Ω.deriv t z).2
  have p := norm_pos_iff.mpr (Ω.returns.nonzero (i+1))
  have q : 0 < ‖deriv ((quad c)^[i+1]) x‖ := by linarith only [p,F]
  have G : ‖dyn c (i+1)‖⁻¹ ≤ 2*S := by
    have X := norm_sub_le (partialSum c (i+1+1)) (partialSum c (i+1))
    rw [partialSum_step,add_sub_cancel_left,norm_inv] at X
    rw [partialSum_step] at v
    linarith only [X,u,v]
  have H : ‖(deriv ((quad c)^[i+1]) x)⁻¹‖ < 3*‖dyn c (i+1)‖⁻¹ := by
    rw [norm_inv,← div_eq_mul_inv,← one_div,div_lt_div_iff₀ q p]
    linarith only [F,q]
  exact ⟨norm_pos_iff.mp q,by linarith only [G,H],H⟩

public theorem late_lift (Ω : Source c k r R A B δ) (p : 0 < S)
    (d : 0 < dist c a) (g : m ≤ n) (l : n ≤ k)
    (o : (quad c)^[m] x = critical m a)
    (v : ‖x-c-partialSum c (m+1)*(a-c)‖ ≤ S*dist c a)
    (f : ∀ i, m ≤ i → i ≤ n → ‖partialSum c (i+1)‖ ≤ S)
    (u : 30*S*dist c a*Real.exp (3072*dist c a/R*weights c n) ≤ R/256) :
    ∃ w, (quad c)^[n] w = critical n a ∧ dist w c ≤ R/256 := by
  have P := Ω.clear.pos
  have D : S ≤ 6*S := by linarith only [p]
  have Y : R/64/4=R/256 := by ring
  rw [← Y]
  apply resume (b:=fun i ↦ 3*‖dyn c i‖⁻¹) (by positivity) (show 0 < 6*S by positivity) d g o
    (v.trans (mul_le_mul_of_nonneg_right D d.le)) (fun i a b ↦ (f i a b).trans D)
    (fun i ↦ by have := norm_pos_iff.mpr (Ω.returns.nonzero i); positivity)
  · intro i z h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact fun y V ↦ late_reciprocal Ω (h.trans l) (f _ (by omega) (by omega)) (f _ z.le h) V
  rw [← Finset.mul_sum,show 16*dist c a/(R/64)*(3*∑ i ∈ Finset.range (n+1), ‖dyn c i‖⁻¹) =
    3072*dist c a/R*weights c n by unfold weights;ring,Y,
    show 5*(6*S*dist c a)=30*S*dist c a by ring]
  exact u

end
end MandelbrotArea.Periods.Surgery.RootFloor
