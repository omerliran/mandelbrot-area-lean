module

public import MandelbrotArea.QuadHighDepth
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
# A uniform small-moment threshold with no rate or depth hypothesis
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
public theorem small (a : 1 ≤ A) (N : ℕ) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → energy c n N ≤ δ →
      ∃ H : ↑components, period H = n+1 ∧ score c H ≤ D := by
  obtain ⟨L,D,l,d,f⟩ := exact_period a zero_lt_one N
  have t : 0 < L := by linarith only [l]
  have y := one_pos.trans_le a
  let Q := 8*(L+2)^(N+1)*A
  have q : 0 < Q := by unfold Q; positivity
  refine ⟨min 1 (1/(2*Q)),D,lt_min zero_lt_one (by positivity),d,?_⟩
  intro c n s p e h
  obtain ⟨w,b⟩ := le_min_iff.mp h
  apply f s p e _ w
  apply deep s t (N:=N)
  have m : Q*energy c n N < 1 := by
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*Q)).mp b]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left e (by positivity)) (positive _ _ _)) m

public theorem vanishing (s : c ∉ attracting) (a : 1 ≤ A) (N : ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∃ᶠ n in atTop,
      ‖dyn c (n+1)‖ ≤ A ∧ energy c n N ≤ δ) : Ample c := by
  obtain ⟨δ,D,w,d,f⟩ := small a N
  apply infinite_scores d
  intro t
  have y := (t.eventually_all (p:=fun H n ↦ period H ≤ n)).mpr
    (fun H _ ↦ eventually_ge_atTop (period H))
  obtain ⟨n,⟨e,r⟩,u,z⟩ := ((h δ w).and_eventually ((eventually_gt_atTop 0).and y)).exists
  obtain ⟨H,b,q⟩ := f s u e r
  have g := z H q
  omega

public theorem floor (a : 1 ≤ A) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ < energy c n N := by
  obtain ⟨δ,D,w,d,f⟩ := small a N
  refine ⟨δ,w,?_⟩
  intro c s h
  have t : {H : ↑components | score c H ≤ D}.Finite := by
    by_contra y
    exact h (infinite_scores d y)
  have y := (t.eventually_all (p:=fun H n ↦ period H ≤ n)).mpr
    (fun H _ ↦ eventually_ge_atTop (period H))
  filter_upwards [eventually_gt_atTop 0,y] with n u z e
  by_contra! r
  obtain ⟨H,b,q⟩ := f s u e r
  have g := z H q
  omega

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
