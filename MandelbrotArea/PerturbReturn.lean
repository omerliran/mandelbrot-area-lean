module

public import MandelbrotArea.PerturbPeriodError
public import MandelbrotArea.ShapeRadial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The scaled critical return as an even analytic family
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

@[expose] public def kernel (H : ↑components) (z : ℂ × ℂ) :=
  let x := lift H z.1
  Shape.phase H x ((quad x)^[period H-1] (z.2 / Shape.scale H x ^ 2 + x))

public lemma act_kernel (H : ↑components) (a z : ℂ) :
    act (kernel H) a z = scaledMap H (lift H a) 1 z := by
  simp only [act,kernel,scaledMap,mul_one]
  congr 1
  rw [← div_pow]
  exact (iterate_succ_apply _ (period H-1) _).symm.trans
    (by rw [Nat.succ_eq_add_one,Nat.sub_add_cancel (period_pos H)])

public lemma kernel_analytic (h : Shape.scale H (lift H a) ≠ 0) (b : ℂ) :
    AnalyticAt ℂ (kernel H) (a,b) := by
  let c := fun z : ℂ × ℂ ↦ lift H z.1
  let d := fun z ↦ Shape.scale H (c z)
  let y := fun z : ℂ × ℂ ↦ z.2 / d z ^ 2 + c z
  have l : AnalyticAt ℂ c (a,b) := (lift_analytic H a).comp_of_eq
    (show AnalyticAt ℂ Prod.fst (a,b) from analyticAt_fst) rfl
  have k : AnalyticAt ℂ d (a,b) := (dyn_analytic _ _).comp l
  have u (i : ℕ) : AnalyticAt ℂ (fun z ↦ (quad (c z))^[i] (y z)) (a,b) := by
    induction i with
    | zero => exact (analyticAt_snd.div (k.pow 2) (pow_ne_zero 2 h)).add l
    | succ i ih =>
      simp only [iterate_succ_apply']
      exact (ih.pow 2).add l
  exact k.mul (u (period H-1))

public lemma scaled_error (l : Step H 128 δ) (v : ‖a‖ ≤ 128) (b : ℂ) (u : ‖b‖ ≤ 128) :
    ‖kernel H (a,b)-b-a‖ ≤ δ := by
  have p : ‖project H (lift H a)‖ ≤ 128 := by rwa [project_lift]
  obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq b (by decide : 0 < 2)
  have d : Shape.scale H (lift H a) ≠ 0 := l.regular _ p
  have m : Shape.phase H (lift H a) (z/Shape.scale H (lift H a)) = z := mul_div_cancel₀ _ d
  have q : ‖z‖ ≤ 128 := by rw [norm_pow] at u;nlinarith
  have g := l.approx _ p _ (show ‖Shape.phase H (lift H a) (z/Shape.scale H (lift H a))‖ ≤ 128
    by rwa [m])
  rw [m,project_lift,quad] at g
  change ‖act (kernel H) a z - z^2 - a‖ ≤ δ
  rw [act_kernel,scaledMap,mul_one,sub_sub]
  exact g

public lemma scaled_iterate (h : Shape.scale H (lift H a) ≠ 0) (n : ℕ) :
    (act (kernel H) a)^[n] = scaledMap H (lift H a) n := by
  funext z
  induction n with
  | zero => simpa only [scaledMap,mul_zero,iterate_zero_apply] using
      (show z = Shape.phase H (lift H a) (z/Shape.scale H (lift H a)) from (mul_div_cancel₀ _ h).symm)
  | succ n ih =>
    rw [iterate_succ_apply',ih,act_kernel,show scaledMap H (lift H a) n z = Shape.phase H (lift H a)
      ((quad (lift H a))^[period H*n] (z/Shape.scale H (lift H a))) from rfl,
      iterate_phase h,← iterate_add_apply,← mul_add,add_comm 1,scaledMap]

public lemma scaled_track (h : Shape.scale H (lift H a) ≠ 0) (n : ℕ) :
    track (kernel H) a n = Shape.sample H n (lift H a) := by
  rw [track,scaled_iterate h,scaledMap,zero_div]
  rfl

end
end MandelbrotArea.Periods.Perturbation
