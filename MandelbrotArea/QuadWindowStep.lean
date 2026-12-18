module

public import MandelbrotArea.QuadWindowAgree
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
# Retaining a smaller positive moment after one step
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
public lemma keep (p : Scale c n ‖critical n c‖ K) (q : Scale a n ‖critical n a‖ A)
    (w : 0 < η) (j : η ≤ 1/2) (t : 0 < T) (d : Contacts.Deep c n (Real.exp (2*T)))
    (h : a ∈ box c n η) :
    Contacts.Deep a n T ∧ reserve a n (4*(η/8)) ≤ reserve c n (4*η) := by
  have b (i) (l : i < n) : 2*T ≤ stretch c n i := stretch_ge d p l
  refine ⟨retain b t j h q,Finset.sum_le_sum ?_⟩
  intro i m
  have l := Finset.mem_range.mp m
  have u := (relative (by linarith only [b i l,t]) j l h).2
  refine le_trans (mul_le_mul_of_nonneg_left (term_le p q l h) (Real.exp_pos _).le) ?_
  rw [← mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_right _ (by unfold Weight.term; positivity)
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left u w.le]

public lemma to_sheet (p : Scale c n ‖critical n c‖ K)
    (t : 0 < ρ) (h : Disk (change c n) c ρ g S) :
    ∃ f : ℂ → ℂ, Sheet (model n) S c (ρ*‖model n c‖) f := by
  let l := fun z : ℂ ↦ (z-model n c)/model n c
  have u := state_ne p le_rfl
  have a := norm_pos_iff.mpr u
  have m : MapsTo l (ball (model n c) (ρ*‖model n c‖)) (ball 0 ρ) := by
    intro z b
    rw [mem_ball_zero_iff,show l z = (z-model n c)/model n c by rfl,norm_div,div_lt_iff₀ a,
      ← dist_eq_norm]
    exact b
  have r (z) (b : z ∈ ball (model n c) (ρ*‖model n c‖)) :
      model n ((g ∘ l) z) = z := by
    rw [comp_apply,factor p,h.right _ (m b)]
    unfold l
    field_simp
    ring
  have b : AnalyticOnNhd ℂ (g ∘ l) (ball (model n c) (ρ*‖model n c‖)) := fun _ v ↦
    (h.analytic _ (m v)).comp ((analyticAt_id.sub analyticAt_const).div analyticAt_const u)
  have e : (g ∘ l) (model n c) = c := by simp [l,h.origin]
  have v := local_left (mem_ball_self (mul_pos t a)) isOpen_ball b r
  rw [e] at v
  exact ⟨g ∘ l,b,h.range.comp m,v,r⟩

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
