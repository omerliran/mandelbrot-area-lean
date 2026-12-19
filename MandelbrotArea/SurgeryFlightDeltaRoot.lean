module

public import MandelbrotArea.SurgeryFlightDeltaCost
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A scale-independent square root bound for the simple-pole error
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightDelta

open Visits Expansion Julia Envelope Recurrence Rescaling.Span.Powers
open QuadTransfer QuadTransfer.Bands.Test
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open QuadTransfer.Bands.Test.Ratio (drop field)
open scoped Classical

variable {u : ℂ} {b b' : ℕ → ℂ} {d θ η ρ μ ν ι γ X T : ℝ}
variable {F G : ℂ → ℂ}

public lemma root (p : 0 ≤ d) (q : d ≤ 1) : cost d ≤ 40*π*Real.sqrt d := by
  rcases p.eq_or_lt with rfl|p
  · simp [cost]
  let s := Real.sqrt d
  have y : 0 < s := by unfold s; positivity
  have t : s^2 = d := Real.sq_sqrt p.le
  have u : s ≤ 1 := by nlinarith only [y,t,q]
  have v : 3/d ≤ (2/s)^2 := by
    rw [div_pow,t]
    exact div_le_div_of_nonneg_right (by norm_num) p.le
  have e := Real.log_le_log (by positivity) v
  rw [Real.log_pow,Nat.cast_ofNat] at e
  have h := Real.log_le_sub_one_of_pos (show 0 < 2/s by positivity)
  have j : d * Real.log (3/d) ≤ 4*s-2*d := by
    have m : d * (2/s) = 2*s := by rw [← t]; field_simp
    linarith only [m,mul_le_mul_of_nonneg_left e p.le,mul_le_mul_of_nonneg_left h p.le]
  have g : d ≤ s := by rw [← t,sq]; exact mul_le_of_le_one_right y.le u
  change cost d ≤ 40*π*s
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left g Real.pi_pos.le,
    mul_le_mul_of_nonneg_left j Real.pi_pos.le,mul_pos Real.pi_pos y]

public theorem small (g : Chain c n b) (l : i ≤ n) (m : j ≤ n)
    (v : ‖critical i c-critical j c‖ ≤ d*‖critical i c‖) (t : d ≤ 1/2) :
    Budget c (velocity c i - velocity c j)
      (fun z ↦ field c i z - field c j z) (40*π*Real.sqrt d) := by
  have y := norm_pos_iff.mpr (regular_point g.regular l)
  have x := (div_le_iff₀ y).mpr v
  have e := x.trans t
  apply (FlightDelta.budget g l m (by
    linarith only [(div_le_iff₀ y).mp e])).increase
  apply (root (by positivity) (e.trans (by norm_num))).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt x) (by positivity)

end FlightDelta

end
end MandelbrotArea.Periods.Surgery
