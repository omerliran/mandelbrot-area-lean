module

public import MandelbrotArea.QuadHighControl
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
# Trading two powers of radius for stability of the estimates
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
open Lift

public lemma express (p : Scale c n r K) (l : i < n) (N : ℕ) :
    atom c n i N = Real.exp (-(N:ℝ)*stretch c n i - Real.log ‖model i c‖)/2 := by
  have v := norm_pos_iff.mpr p.nz
  have w := norm_pos_iff.mpr (state_regular p l.le)
  have y := norm_pos_iff.mpr (state_ne p l.le)
  have g : Real.exp (-stretch c n i) = ‖critical n c‖/‖critical i c‖ := by
    rw [Real.exp_neg,stretch,Real.exp_log (div_pos w v),inv_div]
  rw [atom,dyn_succ,show 2*critical i c * dyn c i = 2*model i c by rw [model]; ring,
    norm_mul,Complex.norm_two,Real.exp_sub,Real.exp_log y,neg_mul,← mul_neg,
    Real.exp_nat_mul,g]
  ring

public lemma margin (p : Scale c n r K) (q : Scale a n d A) (h : a ∈ box c n η)
    (u : ((N:ℝ)+3)*η = 1) (v : ∀ i < n, T ≤ stretch c n i) :
    T * energy a n (N+1+1) ≤ energy c n N := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i m
  have l := Finset.mem_range.mp m
  obtain ⟨x,y⟩ := max_le_iff.mp (h _ l)
  rw [express q l,express p l,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have v₀ : T ≤ Real.exp (stretch c n i) := by
    linarith only [v i l,Real.add_one_le_exp (stretch c n i)]
  apply (mul_le_mul_of_nonneg_right v₀ (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp x).1
    (by positivity : 0 ≤ (N:ℝ)+2),(abs_le.mp y).1,congrArg (fun z ↦ z*stretch c n i) u]

@[expose] public def width (N : ℕ) : ℝ := 1/((N:ℝ)+3)

public lemma width_ok (N : ℕ) : 0 < width N ∧ width N ≤ 1/2 ∧ ((N:ℝ)+3)*width N = 1 := by
  have p : 0 < (N:ℝ)+3 := by positivity
  unfold width
  refine ⟨by positivity,(div_le_div_iff₀ p (by norm_num)).mpr (by linarith),?_⟩
  field_simp

public theorem data (k : 1 ≤ K) (e : 0 < ε) (m : 0 < B) (N : ℕ) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ} {A ρ : ℝ}, 0 < n →
      Scale c n ‖critical n c‖ A → (∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K) →
      Contacts.Deep c n L → energy c n N ≤ B → Data c n ρ (width N) K ε := by
  obtain ⟨_,j,y⟩ := width_ok N
  obtain ⟨T,C,t,_,q⟩ := bounds (N+1) k e
  let E := max (2*T) (C*B)
  have i : 2*T ≤ E := le_max_left _ _
  refine ⟨Real.exp E,by linarith only [i,t,Real.add_one_le_exp E],?_⟩
  intro c n A ρ a s u d z
  have f (j) (l : j < n) : E ≤ stretch c n j := stretch_ge d s l
  refine ⟨a,fun j l ↦ (show 4 ≤ E by linarith only [i,t]).trans (f j l),u,?_⟩
  rintro x ⟨b,h⟩
  have p := u _ b
  apply q a p (retain (fun _ l ↦ i.trans (f _ l)) (by linarith only [t]) j h p)
  apply le_of_mul_le_mul_left _ m
  have a₀ := High.margin s p h y (T:=C*B) (fun j l ↦ (le_max_right _ _).trans (f j l))
  linarith only [a₀,z]

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
