module

public import MandelbrotArea.RimReturnExteriorCompare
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
# Relative log-velocity at every sufficiently deep bounded return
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
namespace ExteriorLift
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Exterior
variable {α η ρ : ℝ} {S : Set ℂ}

open High

public theorem control (N : ℕ) (k : 1 ≤ K) (e : 0 < ε) :
    ∃ R L : ℝ, K ≤ R ∧ 6000*R ≤ L ∧
    ∀ {c M : ℂ} {n i : ℕ}, ‖c‖ ≤ 2 → Scale c n ‖critical n c‖ K → i < n →
      Contacts.Deep c n L →
      Probe c n i N M R K →
      deriv (model n) c ≠ 0 ∧ ‖M‖ ≤ ε*stretch c n i*‖rate c n‖ := by
  have v := one_pos.trans_le k
  have t : 0 < rateCap N := by unfold rateCap; positivity
  have p : 0 ≤ rateCap N/ε := by positivity
  obtain ⟨R,y,q⟩ := compare N k p
  refine ⟨R,max (6000*R) (Real.exp (2*K*(448*K)/ε)),y,
    le_max_left _ _,?_⟩
  intro c M n i c₀ s l f h
  obtain ⟨b,g⟩ := chain s
  have a := norm_pos_iff.mpr (regular_point g.regular le_rfl)
  have z : 2*K*(448*K) ≤ ε*stretch c n i := by
    rw [mul_comm ε,← div_le_iff₀ e,stretch,Real.le_log_iff_exp_le
      (div_pos (norm_pos_iff.mpr (regular_point g.regular l.le)) a),le_div_iff₀ a]
    exact weaker f (le_max_right _ _) i l
  have q₀ (x : ℂ) := q (x:=x) c₀ (Nat.zero_lt_of_lt l) g s (weaker f (le_max_left _ _)) h
  rw [rate_eq g]
  constructor
  · rw [g.variation.deriv]
    have r := q₀ 0 (by simp) (by simpa using p)
    rw [zero_mul] at r
    exact mul_ne_zero g.model_ne r
  by_contra! j
  have d := pos_of_mul_pos_right ((show 0 < 2*K*(448*K) by positivity).trans_le z) e.le
  have m := lt_of_le_of_lt (by positivity) j
  let w := mass b n / M
  refine q₀ w ?_ ?_ (div_mul_cancel₀ _ (norm_pos_iff.mp m)).symm
  · unfold w
    rw [norm_div,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ m]
    linarith only [j,mul_le_mul_of_nonneg_right z (norm_nonneg (mass b n))]
  · unfold w
    rw [norm_div,div_mul_eq_mul_div,div_le_div_iff₀ m e]
    linarith only [mul_lt_mul_of_pos_left j t]


public structure Bounds (a : ℂ) (n : ℕ) (ε : ℝ) : Prop where
  regular : deriv (model n) a ≠ 0
  deep : Contacts.Deep a n 1000
  ratios : ∀ i < n, ‖velocity a i-velocity a n‖ ≤ ε*stretch a n i*‖rate a n‖

public theorem bounds (k : 1 ≤ K) (e : 0 < ε) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, 0 < n →
      Scale c n ‖critical n c‖ K → Contacts.Deep c n L → Bounds c n ε := by
  obtain ⟨R,L,j,p,q⟩ := control 0 k e
  have i₀ : 6000 ≤ L := by linarith only [p,j,k]
  refine ⟨L,i₀,?_⟩
  intro c n m t d
  obtain ⟨b,g⟩ := chain t
  have c₀ := Lift.param_bound m (weaker d (by linarith only [i₀]))
  have z (i : ℕ) (l : i < n) := q c₀ t l d (probe_ratio 0 g l t j (weaker d p))
  exact ⟨(z 0 m).1,weaker d (by linarith only [i₀]),fun i l ↦ (z i l).2⟩

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
