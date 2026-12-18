module

public import MandelbrotArea.QuadMomentBounds
public import MandelbrotArea.QuadTrackBranch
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
# Continuation with variable precision and exponentially separated returns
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
public lemma retain_exp (p : Scale a n r K) (u : 0 < T)
    (d : ∀ i < n, 2*T ≤ stretch c n i) (w : η ≤ 1/2) (h : a ∈ box c n η) :
    Contacts.Deep a n (Real.exp T) := by
  intro i l
  have e := d i l
  have f : T ≤ stretch a n i := by
    linarith only [e,(relative (by linarith only [u,e]) w l h).1]
  have v := norm_pos_iff.mpr p.nz
  have j := norm_pos_iff.mpr (state_regular p l.le)
  rw [stretch,Real.le_log_iff_exp_le (div_pos j v),le_div_iff₀ v] at f
  exact f

public theorem variable_data (k : 1 ≤ K) (v : ρ < 1) :
    ∃ P : ℝ, 6000 ≤ P ∧ ∀ X : ℝ, 3 ≤ X →
    ∀ {c : ℂ} {n : ℕ} {A : ℝ}, 0 < n → Scale c n ‖critical n c‖ A →
    (∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K) →
    Contacts.Deep c n (Real.exp (2*P*X)) →
    Real.exp (P*X)*reserve c n (3*(1/X)) ≤ 1 →
    Data c n ρ (1/X) K (1/X*(1-ρ)/4) := by
  obtain ⟨P,p,h⟩ := bounds k (div_pos (sub_pos.mpr v) (by norm_num : (0:ℝ) < 4))
  refine ⟨P,p,?_⟩
  intro X x c n A m j t d e
  have u : 0 < X := by linarith only [x]
  have y : 1/X ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [x])
  have f : 6000 ≤ P*X := p.trans
    (le_mul_of_one_le_right (by linarith only [p]) (by linarith only [x]))
  have b (i) (l : i < n) : 2*(P*X) ≤ stretch c n i := by
    rw [← mul_assoc]
    exact stretch_ge d j l
  refine ⟨m,fun i l ↦ by linarith only [b i l,f],t,?_⟩
  rintro a ⟨q,z⟩
  have s := t _ q
  rw [show 1/X*(1-ρ)/4 = (1-ρ)/4/X by ring]
  exact h X (by linarith only [x]) m s (retain_exp s (by linarith only [f]) b y z)
    ((mul_le_mul_of_nonneg_left (energy_le j s z) (Real.exp_pos _).le).trans e)

end Moment

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
