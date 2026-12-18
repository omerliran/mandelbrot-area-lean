module

public import MandelbrotArea.QuadProbeScale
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
# A transfer test for a second logarithmic derivative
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
open Punctures

/-- A second transfer with the same parameter singularity. Only the even part
of its regular germ needs a modulus of continuity. -/
@[expose] public def Partner (c : ℂ) (n : ℕ) (M : ℂ) (R A X : ℝ) : Prop :=
  ∃ (F H : ℂ → ℂ) (a v : ℂ), Budget c M F X ∧ View (critical n c) M F H a v R ∧
    ‖a‖ ≤ A ∧ ‖v‖ ≤ A ∧ ‖corrected (critical n c) M H‖ ≤ A ∧
    ∀ z ∈ ball (0:ℂ) R, ‖symmetric H z - H 0‖ ≤ A*‖z‖^2*Weight.energy c n

public lemma base (g : Chain c n b) (d : Contacts.Deep c n 9) :
    ‖model n c‖ ≤ ‖corrected (critical n c) (mass b n) (germ c n b)‖ ∧
    ‖corrected (critical n c) (mass b n) (germ c n b)‖ ≤ 3*‖model n c‖ := by
  let x := corrected (critical n c) (mass b n) (germ c n b)
  have k : 8*‖x-2*model n c‖ ≤ 8*‖model n c‖ :=
    g.constant_term (B:=8) (by norm_num) (by norm_num; exact d)
  have u := norm_sub_norm_le x (2*model n c)
  have v := norm_sub_norm_le (2*model n c) x
  rw [norm_mul,Complex.norm_two] at u v
  rw [norm_sub_rev] at v
  constructor <;> linarith only [k,u,v]

public lemma perturb (p : 1 ≤ K) (e : 1 ≤ K*‖u‖) (t : ‖u‖ ≤ 3*K)
    (b : 2*K*‖x‖*A ≤ 1) (j : ‖v‖ ≤ A) :
    ‖x*v‖ ≤ 1/2 ∧ 1 ≤ 2*K*‖u-x*v‖ ∧ ‖u-x*v‖ ≤ 4*K := by
  have k := one_pos.trans_le p
  have a : 2*K*‖x*v‖ ≤ 1 := by
    rw [norm_mul,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left j (by positivity)).trans b
  have y : ‖x*v‖ ≤ 1/2 := by
    linarith only [a,mul_le_mul_of_nonneg_right p (norm_nonneg (x*v))]
  refine ⟨y,?_,?_⟩
  · linarith only [e,a,mul_le_mul_of_nonneg_left (norm_sub_norm_le u (x*v)) k.le]
  · linarith only [t,y,norm_sub_le u (x*v),p]

public lemma combination (p : 1 ≤ K) (i : 0 ≤ A) (l : 1 ≤ R) (g : Chain c n b)
    (d : Contacts.Deep c n (6000*R)) (k : ‖model n c‖ ≤ K)
    (t : ∀ z ∈ ball (0:ℂ) R, ‖symmetric H z - H 0‖ ≤ A*‖z‖^2*Weight.energy c n)
    (j : 2*K*‖x‖*A ≤ 1) (m : z ∈ ball (0:ℂ) R) :
    ‖symmetric (fun y ↦ germ c n b y - x*H y) z - (germ c n b 0 - x*H 0)‖ ≤
    353*K*R^2*Weight.energy c n := by
  have k₀ := one_pos.trans_le p
  have a := Weight.nonnegative c n
  have b₀ := t z m
  have u := norm_sub_le (symmetric (germ c n b) z - germ c n b 0)
    (x*(symmetric H z-H 0))
  have v : symmetric (fun y ↦ germ c n b y - x*H y) z - (germ c n b 0 - x*H 0) =
      symmetric (germ c n b) z - germ c n b 0 - x*(symmetric H z-H 0) := by
    unfold symmetric
    ring
  rw [v]
  rw [norm_mul] at u
  have w : ‖x‖*A ≤ K := by
    linarith only [j,p,mul_le_mul_of_nonneg_right p (show 0 ≤ ‖x‖*A by positivity)]
  have f : 352*‖model n c‖*‖z‖^2*Weight.energy c n + ‖x‖*(A*‖z‖^2*Weight.energy c n) ≤
       353*K*‖z‖^2*Weight.energy c n := by
    linarith only [mul_le_mul_of_nonneg_right
      (show 352*‖model n c‖+‖x‖*A ≤ 353*K by linarith only [k,w])
      (show 0 ≤ ‖z‖^2*Weight.energy c n by positivity)]
  apply (u.trans ((add_le_add (Weight.even g l d m)
    (mul_le_mul_of_nonneg_left b₀ (norm_nonneg _))).trans f)).trans
  have e := (mem_ball_zero_iff.mp m).le
  gcongr

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
