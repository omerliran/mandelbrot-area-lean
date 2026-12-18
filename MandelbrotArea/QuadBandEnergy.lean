module

public import MandelbrotArea.QuadBandAtom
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
# The weighted inverse derivatives controlling the even part
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

namespace Weight
open Punctures

@[expose] public def term (c : ℂ) (n i : ℕ) :=
  (‖critical n c‖/‖critical i c‖)^2 / ‖dyn c (i+1)‖

@[expose] public def energy (c : ℂ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, term c n i

public lemma nonnegative (c : ℂ) (n : ℕ) : 0 ≤ energy c n := by
  unfold energy term
  positivity

public lemma one (g : Chain c n b) (h : DeepLanding c n r ‖critical n c‖) (l : i < n)
    (v : 2*‖critical n c*z‖ ≤ ‖critical i c‖) :
    ‖critical n c‖^2 *
      ‖symmetric (pole (critical i c) (b i)) (critical n c*z) - pole (critical i c) (b i) 0‖ ≤
    352*‖model n c‖*‖z‖^2 * term c n i := by
  have a := regular_point g.regular l.le
  have p := norm_pos_iff.mpr a
  have e := norm_pos_iff.mpr (regular_deriv g.regular (show i ≤ n+1 by omega))
  apply (mul_le_mul_of_nonneg_left (atom_even a v (b i)) (sq_nonneg ‖critical n c‖)).trans
  simp only [term,dyn_succ,model,norm_mul,Complex.norm_two]
  have o := residue_bound g h l
  have m := h.radius
  have d := norm_pos_iff.mpr (regular_deriv g.regular (Nat.le_succ n))
  have u := h.width
  rw [← h.size]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right o (sq_nonneg ‖z‖)]

public theorem even (g : Chain c n b) (p : 1 ≤ R) (h : Contacts.Deep c n (6000*R))
    (w : z ∈ ball (0:ℂ) R) :
    ‖symmetric (germ c n b) z - germ c n b 0‖ ≤
    352*‖model n c‖*‖z‖^2 * energy c n := by
  obtain ⟨r,t⟩ := chart (regular_point g.regular le_rfl) (K:=1) le_rfl
    (weaker h (by linarith))
  rw [one_mul] at t
  have y (i : ℕ) (l : i < n) : 2*‖critical n c*z‖ ≤ ‖critical i c‖ := by
    rw [norm_mul]
    linarith only [h i l,mul_le_mul_of_nonneg_left
      (mem_ball_zero_iff.mp w).le (norm_nonneg (critical n c)),
      mul_nonneg (norm_nonneg z) (norm_nonneg (critical n c))]
  have e : symmetric (germ c n b) z - germ c n b 0 =
      critical n c^2 * ∑ i ∈ Finset.range n,
        (symmetric (pole (critical i c) (b i)) (critical n c*z) - pole (critical i c) (b i) 0) := by
    simp only [symmetric,germ,background,differential,mul_zero,mul_neg,
      Finset.sum_sub_distrib,← Finset.sum_div,Finset.sum_add_distrib]
    ring
  rw [e,norm_mul,norm_pow,energy,Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i m ↦
    one g t (Finset.mem_range.mp m) (y i (Finset.mem_range.mp m))

end Weight

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
