module

public import MandelbrotArea.PushOdd
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A lower bound on the error in the transfer equation

The symmetric combination annihilates a simple pole at zero. Measuring
the original function on a small disk detects the amount lost.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

@[expose] public def Sends (c : ℂ) (H G : ℂ → ℂ) :=
  ∀ᵐ z : ℂ ∂volume, H z + H (-z) = (2*z)^2 * G (quad c z)

public theorem gain (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (p : 0 < r) (l : r ≤ 4) (a : ℂ) :
    2*π*r*‖a‖ ≤ 2*(∫ z in ball 0 r, ‖H z‖) +
      ∫ z in ball (0:ℂ) 4, ‖H z+a/z-G z‖ := by
  have t := compare j v.norm (budget_integrable u a r) (room _ _ _) (by
    filter_upwards [s] with z e
    rw [← norm_mul,← e]
    exact pair _ _ _ _)
  rw [drop_mass u a p l] at t
  have k : IntegrableOn (fun z ↦ H z+a/z) (ball (0:ℂ) 4) := u.add (center a 4)
  have m : IntegrableOn (fun z ↦ ‖H z+a/z-G z‖) (ball (0:ℂ) 4) := (k.sub v).norm
  have x : (∫ z in ball (0:ℂ) 4, ‖H z+a/z‖ - ‖G z‖) ≤
      ∫ z in ball (0:ℂ) 4, ‖H z+a/z-G z‖ :=
    setIntegral_mono_on (k.norm.sub v.norm) m measurableSet_ball
      (fun z _ ↦ norm_sub_norm_le (H z+a/z) (G z))
  rw [integral_sub k.norm v.norm] at x
  linarith only [t,x]

/-- The optimization in the auxiliary radius is performed here. -/
public theorem loss (j : ‖c‖ ≤ 2) (s : Sends c H G)
    (u : IntegrableOn H (ball 0 4)) (v : IntegrableOn G (ball 0 4))
    (p : 0 < ‖a‖) (l : ‖a‖ ≤ B)
    (h : ∀ r : ℝ, 0 < r → r ≤ 4 → (∫ z in ball 0 r, ‖H z‖) ≤ 6*π*r^2*B) :
    π*‖a‖^2 ≤ 12*B * (∫ z in ball (0:ℂ) 4, ‖H z+a/z-G z‖) := by
  let r := ‖a‖/(12*B)
  have y := p.trans_le l
  have b : 0 < r := by unfold r; positivity
  have e : r ≤ 4 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have m := gain j s u v b e a
  have t : 2*π*r*‖a‖ - 12*π*r^2*B = π*‖a‖^2/(12*B) := by
    unfold r
    field_simp
    ring
  rw [mul_comm (12*B),← div_le_iff₀ (by positivity),← t]
  linarith only [m,h r b e]

end
end MandelbrotArea.Periods.Pushforward
