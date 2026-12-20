module

public import MandelbrotArea.SurgeryRootFloorSeparation
public import MandelbrotArea.SurgeryRootFloorBackward
public import MandelbrotArea.RimReturnPlaneDuoShadow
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
# Derivative ratios on a common inverse branch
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

public lemma scaled_deriv (Ω : Source c k r R A B δ) (l : i ≤ k)
    (w : 256*ν ≤ 1) (u : x ∈ ball c (ν*R)) :
    ‖deriv ((quad c)^[i]) x - dyn c i‖ ≤ (1536*ν)*‖dyn c i‖ := by
  have p := Ω.clear.pos
  have t := norm_pos_iff.mpr (Ω.returns.nonzero i)
  have V : ∀ y ∈ ball c (R/64/2), ‖deriv ((quad c)^[i]) y‖ < 3*‖dyn c i‖ := by
    intro y a
    have d := Ω.deriv l (x:=y) (by rw [show R/128=R/64/2 by ring];exact a)
    linarith only [d.1,t]
  have z := local_variation (show 0 < R/64 by positivity)
    ((iterate_entire c i).deriv.mono (subset_univ _)) V
    (show ν*R ≤ R/64/4 by linarith only [mul_le_mul_of_nonneg_right w p.le]) u
  rw [(state c c i).2.deriv] at z
  apply z.le.trans_eq
  field_simp
  ring

public lemma quotient_error {a b u v : ℂ} (q : b ≠ 0) (o : 0 ≤ ε)
    (α : ‖u-a‖ ≤ ε*‖a‖) (β : ‖v-b‖ ≤ ε*‖b‖)
    (d : ‖b‖ ≤ 2*‖v‖) :
    ‖u/v - a/b‖ ≤ 4*ε*‖a/b‖ := by
  have g := norm_pos_iff.mpr q
  have j : 0 < ‖v‖ := by linarith only [d,g]
  have h : v ≠ 0 := norm_pos_iff.mp j
  have M : ‖u*b-a*v‖ ≤ 2*ε*‖a‖*‖b‖ := by
    rw [show u*b-a*v=(u-a)*b-a*(v-b) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    linarith only [mul_le_mul_of_nonneg_right α g.le,mul_le_mul_of_nonneg_left β (norm_nonneg a)]
  rw [div_sub_div _ _ h q,norm_div,norm_mul,norm_div,← mul_div_assoc,
    div_le_iff₀ (mul_pos j g)]
  rw [show 4*ε*‖a‖/‖b‖*(‖v‖*‖b‖)=4*ε*‖a‖*‖v‖ by field_simp]
  rw [mul_comm v a]
  linarith only [M,mul_le_mul_of_nonneg_left d (show 0 ≤ ε*‖a‖ by positivity)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
