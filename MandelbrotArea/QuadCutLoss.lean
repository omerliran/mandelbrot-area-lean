module

public import MandelbrotArea.QuadCutBudget
public import MandelbrotArea.PushBandLoss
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

/-!
# The integral loss from adding the two reflected values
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
namespace Cutoff

/-- The deficit in the triangle inequality at one reflected pair. -/
@[expose] public def loss (F : ℂ → ℂ) (z : ℂ) :=
  ‖F z‖ + ‖F (-z)‖ - ‖F z + F (-z)‖

public lemma loss_nonneg (F : ℂ → ℂ) (z : ℂ) : 0 ≤ loss F z :=
  sub_nonneg.mpr (norm_add_le _ _)

public lemma reflected (u : IntegrableOn F (ball 0 r)) :
    IntegrableOn (fun z ↦ F (-z)) (ball 0 r) := by
  rw [← show Neg.neg ⁻¹' ball (0:ℂ) r = ball 0 r by ext; simp]
  exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℂ).measurableEmbedding).mpr u

public lemma loss_integrable (u : IntegrableOn F (ball 0 r)) :
    IntegrableOn (loss F) (ball 0 r) :=
  (u.norm.add (reflected u).norm).sub (u.add (reflected u)).norm

public theorem integral_loss (j : ‖c‖ ≤ 2) (p : Pushforward.Sends c F G)
    (u : IntegrableOn F (ball 0 4)) (v : IntegrableOn G (ball 0 4)) :
    (∫ z in ball 0 4, loss F z) ≤ 2*(∫ z in ball 0 4, ‖F z-G z‖) := by
  have t := reflected u
  have a : IntegrableOn (fun z ↦ ‖F z + F (-z)‖) (ball 0 4) := (u.add t).norm
  have b : (∫ z in ball 0 4, ‖G z‖) ≤
      ∫ z in ball 0 4, (1/2:ℝ)*‖F z + F (-z)‖ := by
    refine Pushforward.compare j v.norm (a.const_mul _) (fun z ↦ by positivity) ?_
    filter_upwards [p] with z e
    rw [← norm_mul,← e,neg_neg,add_comm (F (-z)) (F z)]
    linarith
  have k : (∫ z in ball 0 4, ‖F z‖ - ‖G z‖) ≤ ∫ z in ball 0 4, ‖F z-G z‖ :=
    setIntegral_mono_on (u.norm.sub v.norm) (u.sub v).norm measurableSet_ball
      (fun _ _ ↦ norm_sub_norm_le _ _)
  rw [integral_sub u.norm v.norm] at k
  rw [integral_const_mul] at b
  unfold loss
  have s : IntegrableOn (fun z ↦ ‖F z‖+‖F (-z)‖) (ball 0 4) := u.norm.add t.norm
  rw [integral_sub s a,integral_add u.norm t.norm,
    Pushforward.reflected (fun z ↦ ‖F z‖)]
  linarith only [b,k]

@[expose] public def balance (c x z : ℂ) := x/(z-c) - x/z

public lemma balance_int (c x : ℂ) : IntegrableOn (balance c x) (ball 0 4) :=
  (Pushforward.atom c x 0 4).sub (Pushforward.center x 4)

public lemma balance_bound (c x : ℂ) :
    (∫ z in ball 0 4, ‖balance c x z‖) ≤ 16*π*‖x‖ := by
  have a := (Pushforward.atom c x 0 4).norm
  have b := (Pushforward.center x 4).norm
  have e : (∫ z in ball 0 4, ‖balance c x z‖) ≤ ∫ z in ball (0:ℂ) 4, ‖x/(z-c)‖+‖x/z‖ :=
    setIntegral_mono_on (balance_int c x).norm (a.add b) measurableSet_ball
      (fun _ _ ↦ norm_sub_le _ _)
  rw [integral_add a b] at e
  have t := Pushforward.atom_upper 0 x
  simp only [sub_zero] at t
  linarith only [e,t,Pushforward.atom_upper c x]

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
