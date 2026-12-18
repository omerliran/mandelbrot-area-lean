module

public import MandelbrotArea.QuadMomentExponent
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
# Coverage under decay slower than any power of the time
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
@[expose] public def clock (n : ℕ) := Real.sqrt (Real.log ((n:ℝ)+1))

public theorem clock_large : Tendsto clock atTop atTop := by
  have a : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp a)

public lemma clock_mass (s : c ∉ attracting) (n : ℕ) :
    weights c n ≤ Real.exp ((2*clock n)^2) := by
  have p : 1 ≤ (n:ℝ)+1 := by simp
  rw [clock,mul_pow,Real.sq_sqrt (Real.log_nonneg p),
    show (2:ℝ)^2 = ((4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
    Real.exp_log (one_pos.trans_le p)]
  exact (no_short_of_out s n).mass

public theorem subpower (a : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ}, c ∉ attracting →
    (∃ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A ∧
      Weight.energy c n ≤ Real.exp (-C*Real.sqrt (Real.log ((n:ℝ)+1)))) →
    Ample c := by
  obtain ⟨Q,q,t⟩ := criterion a
  refine ⟨2*Q,by linarith only [q],?_⟩
  intro c s h
  apply t s
  apply (h.and_eventually (clock_large.eventually (eventually_ge_atTop 3))).mono
  rintro n ⟨⟨p,b⟩,d⟩
  refine ⟨p,2*clock n,by linarith only [d],clock_mass s n,?_⟩
  apply (mul_le_mul_of_nonneg_left b (Real.exp_pos _).le).trans
  rw [← Real.exp_add,clock,show Q*(2*Real.sqrt (Real.log ((n:ℝ)+1))) +
      -(2*Q)*Real.sqrt (Real.log ((n:ℝ)+1)) = 0 by ring,Real.exp_zero]

public theorem floor (a : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ {c : ℂ}, c ∉ attracting → ¬Ample c →
    ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A →
      Real.exp (-C*Real.sqrt (Real.log ((n:ℝ)+1))) < Weight.energy c n := by
  obtain ⟨C,u,h⟩ := subpower a
  refine ⟨C,u,?_⟩
  intro c s f
  by_contra x
  exact f (h s ((not_eventually.mp x).mono fun _ j ↦
    ⟨(not_imp.mp j).1,le_of_not_gt (not_imp.mp j).2⟩))

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
