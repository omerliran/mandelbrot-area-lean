module

public import MandelbrotArea.QuadMomentSplit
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
# Converting a saving in the unweighted sum into a positive moment
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
namespace Moment
variable {β γ L Y : ℝ} {k : ℕ}
@[expose] public def degree (δ β : ℝ) : ℝ := δ/(2*(δ+β))

public lemma range (p : 0 < δ) (u : 0 < β) :
    0 < degree δ β ∧ degree δ β ≤ 1/2 := by
  unfold degree
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [u])⟩

public theorem saving (s : c ∉ attracting) (p : 0 < δ) (u : 0 < β) (b : 0 < T)
    (h : T^δ*Weight.energy c n ≤ B) (a : weights c n ≤ C*T^β) :
    reserve c n (4*degree δ β) ≤ B+C := by
  have j := range p u
  let t := (δ+β)*Real.log T/2
  have x : 4*degree δ β*t = Real.log T*δ := by
    unfold degree t
    field_simp
    ring
  have y : (2-4*degree δ β)*t = Real.log T*β := by
    rw [sub_mul,x]
    unfold t
    ring
  have r := interpolate (n:=n) s (by linarith only [j.1] : 0 ≤ 4*degree δ β)
    (by linarith only [j.2]) x y
  rw [Real.exp_neg,← Real.rpow_def_of_pos b,← Real.rpow_def_of_pos b] at r
  refine r.trans (add_le_add h ?_)
  rw [inv_mul_le_iff₀ (Real.rpow_pos_of_pos b β),mul_comm]
  exact a

public theorem from_time (s : c ∉ attracting) (p : 0 < δ)
    (h : ((n:ℝ)+1)^δ * Weight.energy c n ≤ B) :
    reserve c n (4*degree δ 4) ≤ B+1 := by
  apply saving s p (by norm_num) (by positivity) h
  rw [one_mul,show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  exact (no_short_of_out s n).mass

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
