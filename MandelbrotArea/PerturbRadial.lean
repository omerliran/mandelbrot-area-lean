module

public import MandelbrotArea.PerturbRows
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Absolute error of the unweighted family of radial limits
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

@[expose] public def atomError (H : ↑components) :=
  ∑' w : UnitPoint, ‖localAtom H w.val - scaledRadial w.val‖

public lemma share_difference (H : ↑components) (k : ℕ) :
    HasSum (fun w : UnitPoint ↦ |localShare H k w.val - share k w.val|)
      |localArea H k - Periods.area k| := by
  apply (row_total (fun i ↦ |localArea H i - Periods.area i|)
    (by simp [no_constant,Periods.area,layer_zero]) k).congr_fun
  intro w
  simp only [localShare,share]
  split
  · rw [← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  simp

public lemma difference_sum (H : ↑components) :
    HasSum (fun w : UnitPoint ↦ ∑' k, |localShare H k w.val - share k w.val|) (totalError H) := by
  let f := fun k (w : UnitPoint) ↦ |localShare H k w.val - share k w.val|
  have r (k) : HasSum (f k) |localArea H k - Periods.area k| := share_difference H k
  have e : (fun k ↦ ∑' w, f k w) = (fun k ↦ |localArea H k - Periods.area k|) :=
    funext fun k ↦ (r k).tsum_eq
  have u : Summable (uncurry f) := (summable_prod_of_nonneg (f:=uncurry f)
    (fun _ ↦ abs_nonneg _)).mpr ⟨fun k ↦ (r k).summable,by
      change Summable (fun k ↦ ∑' w, f k w)
      rw [e]
      exact ((local_sum H).1.summable.sub area_sum).abs⟩
  have v : (∑' w, ∑' k, f k w) = totalError H := by
    rw [u.tsum_comm]
    exact tsum_congr fun k ↦ (r k).tsum_eq
  rw [← v]
  exact u.prod_symm.prod.hasSum

public lemma atom_bound (H : ↑components) (w : UnitPoint) :
    ‖localAtom H w.val - scaledRadial w.val‖ ≤
      2*(∑' k, |localShare H k w.val - share k w.val|) := by
  rw [localAtom,scaledRadial_eq w.property,atom,← mul_sub,← Complex.ofReal_sub,
    norm_mul,norm_neg,Complex.norm_two,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (abs_sum ((localShare_sum H w.val).hasSum.sub (shares_summable w.val).hasSum)) (by norm_num)

public theorem variation (H : ↑components) :
    Summable (fun w : UnitPoint ↦ ‖localAtom H w.val - scaledRadial w.val‖) ∧
    atomError H ≤ 2*totalError H := by
  have b := (difference_sum H).mul_left 2
  have j := b.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (atom_bound H)
  exact ⟨j,(Summable.tsum_le_tsum (atom_bound H) j b.summable).trans b.tsum_eq.le⟩

@[expose] public def localTotal (H : ↑components) :=
  ∑' w : UnitPoint, localAtom H w.val

public lemma sum_bound (H : ↑components) :
    ‖localTotal H - radialTotal‖ ≤ atomError H := by
  have t : Summable (fun w : UnitPoint ↦ scaledRadial w.val) := by
    simpa only [pow_zero,one_mul] using moment_summable 0
  rw [localTotal,radialTotal,← (local_total H).summable.tsum_sub t]
  exact norm_tsum_le_tsum_norm (variation H).1

end
end MandelbrotArea.Periods.Perturbation
