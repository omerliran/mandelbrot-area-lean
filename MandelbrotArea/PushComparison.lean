module

public import MandelbrotArea.PushLinear
public import MandelbrotArea.PushPrecritical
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
# Comparing two preimages of zero

Subtracting the two identities removes the common critical value
from the displacement estimate. The depths may differ.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section


variable {a b c z w : ℂ} {i j n : ℕ} {R r t L A B : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H : ℂ → ℂ}

variable {X D : ℕ → ℂ}

public lemma extra_pole (a : ℂ) (v : IntegrableOn F (ball 0 4)) (c : ℂ) :
    (∫ z in ball (0:ℂ) 4, ‖a*(z-c)⁻¹ + F z‖) ≤
      8*π*‖a‖ + ∫ z in ball 0 4, ‖F z‖ := by
  have u : IntegrableOn (fun z ↦ ‖a‖*‖z-c‖⁻¹) (ball 0 4) :=
    (pole_integrable c 0 4).const_mul _
  refine le_trans (b:=∫ z in ball (0:ℂ) 4, ‖a‖*‖z-c‖⁻¹ + ‖F z‖) ?_ ?_
  · refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (u.add v.norm) ?_
    filter_upwards with z
    simpa only [norm_mul,norm_inv] using norm_add_le (a*(z-c)⁻¹) (F z)
  rw [integral_add u v.norm, integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left (pole_max c 0 (by norm_num : (0:ℝ) < 4)) (norm_nonneg a)]

public theorem Orbit.compare {Y E : ℕ → ℂ} {m : ℕ}
    (s : Orbit c n X D) (t : Orbit c m Y E) (j : ‖c‖ ≤ 2)
    (p : ‖X 0‖ ≤ 2) (q : ‖Y 0‖ ≤ 2) (u : X n = 0) (v : Y m = 0) :
    ‖D n - E m‖^2 ≤ 48 * (total n D + total m E) *
      (2*‖signed n D - signed m E‖ + penalty ‖X 0 - Y 0‖) := by
  let x := fun b : Bool ↦ if b then X else Y
  let d := fun b : Bool ↦ if b then D else E
  let N := fun b : Bool ↦ if b then n else m
  let α := fun b : Bool ↦ if b then (1:ℂ) else -1
  have h (b) (_ : b ∈ Finset.univ) : Orbit c (N b) (x b) (d b) := by
    cases b
    · exact t
    · exact s
  have l := combined h j α
  simp [α, N, x, d, load, u, v, ← sub_eq_add_neg] at l
  have k (z : ℂ) :
      signed n D * (z-c)⁻¹ + ((z-X 0)⁻¹-(z-c)⁻¹) +
        ((z-c)⁻¹-(z-Y 0)⁻¹ - signed m E * (z-c)⁻¹) =
        (signed n D-signed m E) * (z-c)⁻¹ + ((z-X 0)⁻¹-(z-Y 0)⁻¹) := by ring
  simp_rw [k] at l
  have a := extra_pole (signed n D - signed m E)
    (F:=fun z ↦ (z-X 0)⁻¹-(z-Y 0)⁻¹)
    ((inv_integrable _ _ _).sub (inv_integrable _ _ _)) c
  have b := shift_pair p q
  rw [norm_sub_rev (Y 0)] at b
  have w : 0 ≤ 12*(total n D+total m E) := by unfold total; positivity
  apply le_of_mul_le_mul_left _ Real.pi_pos
  linarith only [l,mul_le_mul_of_nonneg_left a w,mul_le_mul_of_nonneg_left b w]

open Rigidity Rigidity.Backward

public theorem compare_landings {m : ℕ} (s : Lands c z n) (t : Lands c w m) (j : ‖c‖ ≤ 2) :
    ‖(derivative c z n)⁻¹ - (derivative c w m)⁻¹‖^2 ≤
      48 * (sums c z n + sums c w m) *
      (2*‖partialSum c z n - partialSum c w m‖ + penalty ‖z-w‖) :=
  (landing s).compare (landing t) j (preimage_bound j s.end_x) (preimage_bound j t.end_x)
    s.end_x t.end_x

end
end MandelbrotArea.Periods.Pushforward
