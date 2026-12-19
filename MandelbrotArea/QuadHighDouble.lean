module

public import MandelbrotArea.QuadHighHalf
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
# Higher-order estimates for the rescaled double poles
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
variable (orbit₀ : Chain c n b) (chart₀ : DeepLanding c n r ‖critical n c‖)
    (s : Scale c n ‖critical n c‖ K) (v₀ : Chain c i b') (idx : i ≤ n)
include orbit₀ chart₀ s v₀ idx

public lemma column (t : j < i) (w : z ∈ ball (0:ℂ) (half c n j)) :
    ‖critical n c^2 * pole (critical j c) (b' j) (critical n c*z)‖ ≤
      128*K/‖dyn c (j+1)‖ := by
  have p := regular_point v₀.regular t.le
  have o := norm_pos_iff.mpr p
  obtain ⟨e,a⟩ := away s.nz p w
  rw [norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_left (double o e a _) (sq_nonneg _)).trans
  have b₀ := Weight.distance chart₀ (t.trans_le idx)
  have c₀ := Prefix.residue orbit₀ chart₀ idx v₀ t.le
  have m := norm_pos_iff.mpr (regular_deriv orbit₀.regular (show j ≤ n+1 by omega))
  have q := norm_pos_iff.mpr (regular_deriv orbit₀.regular (Nat.le_succ n))
  have y := chart₀.radius
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left s.upper (by norm_num : (0:ℝ) ≤ 128)) (norm_nonneg _))
  rw [model,dyn_succ,norm_mul,norm_mul,norm_mul,Complex.norm_two,← chart₀.size]
  field_simp
  linarith only [b₀,mul_le_mul_of_nonneg_right c₀ o.le,o]

public theorem prefix_fit (d : Contacts.Deep c n (2*R)) (N : ℕ) :
    Fits (Prefix.scaled c n i b') N R (cost K N*energy c n (N+1)) := by
  let P := fun j z ↦ critical n c^2 * pole (critical j c) (b' j) (critical n c*z)
  have e : Prefix.scaled c n i b' = fun z ↦ ∑ j ∈ Finset.range i, P j z := by
    funext z
    simp only [Prefix.scaled,background,differential,Finset.mul_sum,P]
  rw [e]
  apply pack s.one idx
  intro j t
  have p := regular_point v₀.regular t.le
  apply shrink s.nz p d (t.trans_le idx) _ (fun _ w ↦ column orbit₀ chart₀ s v₀ idx t w) N
  intro z w
  have a := norm_pos_iff.mp (away s.nz p w).1
  have u : AnalyticAt ℂ (fun z ↦ critical n c*z-critical j c) z :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact analyticAt_const.mul ((analyticAt_const.div (u.pow _) (pow_ne_zero 2 a)).add
    (analyticAt_const.div u a))

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
