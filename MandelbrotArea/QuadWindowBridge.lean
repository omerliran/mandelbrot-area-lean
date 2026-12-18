module

public import MandelbrotArea.QuadWindowAnnulus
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
# Passing from a nonzero level to a uniformly marked multiplier chart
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
namespace Window
variable {H H' : ↑components}
public structure Tiny (d : ℝ) : Prop where
  pos : 0 < d
  inner : 2*d ≤ aperture
  small : factorCap*(2*d) < 1
  mark : 4096*(2*d) < 1/8192

public theorem tiny : ∃ d : ℝ, Tiny d := by
  have y := aperture_pos
  have f : 0 < factorCap := by unfold factorCap; positivity
  obtain ⟨d,p,q⟩ := exists_between
    (show 0 < min (aperture/2) (min (1/(2*factorCap)) (1/8192/(2*4096))) by positivity)
  rw [lt_min_iff,lt_min_iff,lt_div_iff₀ (show 0 < 2*factorCap by positivity)] at q
  exact ⟨d,p,by linarith only [q.1],by linarith only [q.2.1],by linarith only [q.2.2]⟩

public lemma Tiny.inner_lt (t : Tiny d) : d < aperture := by linarith only [t.inner,t.pos]

public lemma Tiny.connect (t : Tiny d) (s : c ∉ attracting)
    (e : ‖model n x‖ = d) (h : Contacts.Deep x n 1000) :
    ∃ H : ↑components, period H = n+1 ∧ source H n (model n x) = x := by
  have k : ‖dyn x (n+1)‖ = 2*d := by rw [relation,norm_mul,Complex.norm_two,e]
  have l : critical n x ≠ 0 := by
    intro b
    rw [model,b,mul_zero,norm_zero] at e
    exact t.pos.ne e
  have j : LocalCubic.Rate.Delayed x n 1 := by
    intro i r
    rw [one_mul] at r
    exact weaker h (by norm_num : (16:ℝ) ≤ 1000) i (by omega)
  have u : LocalCubic.Laps.Small x n 1 := by
    rw [LocalCubic.Laps.Small,Nat.cast_one,one_pow,mul_one,Nat.mul_one,k]
    exact t.small
  obtain ⟨G,z,a,_,b,f,v,_⟩ := LocalCubic.Laps.detect s (by decide) j u l
  rw [one_mul] at f
  have y := Nat.mod_lt n (period_pos G)
  have i : period G = n+1 := by omega
  rw [pow_one,Nat.cast_one,one_pow,mul_one,k] at v
  refine ⟨G,i,?_⟩
  rw [← a]
  exact source_value i (v.trans_lt t.mark)

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
