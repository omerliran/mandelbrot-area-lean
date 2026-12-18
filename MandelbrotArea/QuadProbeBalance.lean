module

public import MandelbrotArea.QuadBandBoundary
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
# Combining two finite transfers at one parameter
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
/-- The defect away from the prescribed parameter term has an L¹ bound. -/
public structure Budget (c M : ℂ) (F : ℂ → ℂ) (X : ℝ) : Prop where
  integrable : IntegrableOn F (ball 0 4)
  transfer : ∃ G : ℂ → ℂ, IntegrableOn G (ball 0 4) ∧
    Pushforward.Sends c F (fun z ↦ F z - G z - M*(1/(z-c)-1/z)) ∧
    (∫ z in ball 0 4, ‖G z‖) ≤ X

namespace Budget
variable (p : Budget c J F X)
include p

public theorem subtract (q : Budget c M G D) (a : ℂ) :
    Budget c (J-a*M) (fun z ↦ F z - a*G z) (X+‖a‖*D) := by
  obtain ⟨f,w,s,b⟩ := p.transfer
  obtain ⟨g,r,t,d⟩ := q.transfer
  refine ⟨p.integrable.sub (q.integrable.const_mul a),
    fun z ↦ f z - a*g z,w.sub (r.const_mul a),?_,?_⟩
  · filter_upwards [s,t] with z v e
    linear_combination v - a*e
  have v : (∫ z in ball 0 4, ‖f z - a*g z‖) ≤
      ∫ z in ball 0 4, ‖f z‖ + ‖a‖ * ‖g z‖ := by
    apply setIntegral_mono_on (w.sub (r.const_mul a)).norm
      (w.norm.add (r.norm.const_mul _)) measurableSet_ball
    intro z _
    change ‖f z - a*g z‖ ≤ ‖f z‖ + ‖a‖*‖g z‖
    rw [← norm_mul]
    exact norm_sub_le _ _
  rw [integral_add w.norm (r.norm.const_mul _),integral_const_mul] at v
  exact v.trans (add_le_add b (mul_le_mul_of_nonneg_left d (norm_nonneg _)))

public lemma increase (a : X ≤ D) : Budget c J F D := by
  obtain ⟨f,w,s,b⟩ := p.transfer
  exact ⟨p.integrable,f,w,s,b.trans a⟩

public lemma loss_le (h : ‖c‖ ≤ 2) (l : J = 0) :
    (∫ z in ball 0 4, Cutoff.loss F z) ≤ 2*X := by
  obtain ⟨f,w,s,b⟩ := p.transfer
  simp only [l,zero_mul,sub_zero] at s
  have e := Cutoff.integral_loss h s p.integrable (p.integrable.sub w)
  simp only [sub_sub_cancel] at e
  exact e.trans (mul_le_mul_of_nonneg_left b (by norm_num))

end Budget

public lemma budget (g : Chain c n b) (q : Tube c n r R B) (s : Scale c n r K) :
    Budget c (mass b n) (adjusted c n r b) (Cutoff.allowance K) :=
  ⟨q.adjusted_integrable b _,Cutoff.residual c n r,q.residual_integrable s.nz _,
    q.equation g,q.budget s 4⟩

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
