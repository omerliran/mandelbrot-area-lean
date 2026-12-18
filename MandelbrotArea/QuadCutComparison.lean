module

public import MandelbrotArea.QuadCutLoss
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
# A period-independent integral test on a critical annulus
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

namespace Tube
variable (h : Tube c n r R B) (s : Scale c n r K)
include h s

public theorem bound (j : ‖c‖ ≤ 2) (g : Chain c n b) :
    (∫ z in ball 0 4, loss (adjusted c n r b) z) ≤
      2*(allowance K + 16*π*‖mass b n‖) := by
  let F := adjusted c n r b
  let G := fun z ↦ residual c n r z + balance c (mass b n) z
  have p : Pushforward.Sends c F (fun z ↦ F z - G z) := by
    filter_upwards [h.equation g] with z e
    unfold F G balance
    rw [e]
    ring
  have v := h.residual_integrable s.nz 4
  have w := balance_int c (mass b n)
  have a := h.adjusted_integrable b 4
  have u : IntegrableOn G (ball 0 4) := v.add w
  have y := integral_loss j p a (a.sub u)
  simp only [sub_sub_cancel] at y
  refine y.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have t : (∫ z in ball 0 4, ‖G z‖) ≤
      ∫ z in ball 0 4, ‖residual c n r z‖+‖balance c (mass b n) z‖ :=
    setIntegral_mono_on u.norm (v.norm.add w.norm) measurableSet_ball
      (fun _ _ ↦ norm_add_le _ _)
  rw [integral_add v.norm w.norm] at t
  exact t.trans (add_le_add (h.budget s 4) (balance_bound c (mass b n)))

public theorem annular (j : ‖c‖ ≤ 2) (g : Chain c n b) (u : MeasurableSet U)
    (e : ∀ z ∈ U, r < ‖z‖ ∧ ‖z‖ < 500*B ∧ ‖z‖ < 4) :
    IntegrableOn (loss (form c n b)) U ∧
    (∫ z in U, loss (form c n b) z) ≤ 2*(allowance K + 16*π*‖mass b n‖) := by
  have l : U ⊆ ball (0:ℂ) 4 := fun z m ↦ mem_ball_zero_iff.mpr (e z m).2.2
  have a := loss_integrable (h.adjusted_integrable b 4)
  have y : EqOn (loss (adjusted c n r b)) (loss (form c n b)) U := by
    intro z m
    obtain ⟨p,v,_⟩ := e z m
    unfold loss
    rw [h.outside p v,h.outside (z:=-z) (by rwa [norm_neg]) (by rwa [norm_neg])]
  refine ⟨(a.mono_set l).congr_fun y u,?_⟩
  rw [← setIntegral_congr_fun u y]
  exact (setIntegral_mono_set a (Eventually.of_forall (loss_nonneg _))
    (Eventually.of_forall fun _ m ↦ l m)).trans (h.bound s j g)

end Tube

public theorem comparison (j : ‖c‖ ≤ 2) (g : Chain c n b)
    (s : Scale c n r K) (d₀ : K ≤ A) (h : Punctures.Contacts.Deep c n (6000*A))
    (u : MeasurableSet U) (e : ∀ z ∈ U, r < ‖z‖ ∧ ‖z‖ < 3000*A*r ∧ ‖z‖ < 4) :
    IntegrableOn (loss (form c n b)) U ∧
    (∫ z in U, loss (form c n b) z) ≤ 2*(allowance K + 16*π*‖mass b n‖) := by
  have v : 1 ≤ 6*A := by linarith only [s.one,d₀]
  obtain ⟨R,a⟩ := chart s.nz v (by convert h using 1; ring)
  rw [s.radius] at a
  have p : 0 < r := s.radius ▸ norm_pos_iff.mpr s.nz
  have d : 6*r^2 ≤ R := by
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (regular_deriv g.regular (Nat.le_succ n)))
    rw [a.size]
    have t := s.upper.trans d₀
    rw [← s.dyn] at t
    linarith only [mul_le_mul_of_nonneg_right t p.le]
  apply (show Tube c n r R (6*A*r) from ⟨a,p,d⟩).annular s j g u
  rw [show 500*(6*A*r)=3000*A*r by ring]
  exact e

end Cutoff

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
