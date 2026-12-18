module

public import MandelbrotArea.PerturbScaled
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
# Putting back all roots of minus one at each period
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

public abbrev UnitPoint := {z : ℂ | ‖z‖ = 1}

public lemma row (k : ℕ) : HasSum (fun w : UnitPoint ↦ share k w.val) (Periods.area k) := by
  have f := share_summable.prod_factor k
  have s : support (share k) ⊆ {z : ℂ | ‖z‖ = 1} := by
    intro w hw
    have e : w^k = -1 := by
      by_contra t
      exact hw (by simp [share,t])
    have t := congrArg norm e
    rw [norm_pow,norm_neg,norm_one] at t
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one (order_pos e).ne').mp
      (t.trans (one_pow _).symm)
  have e := (tsum_subtype_eq_of_support_subset s).trans (share_total k)
  exact e ▸ (f.subtype _).hasSum

public lemma no_constant (H : ↑components) : localArea H 0 = 0 := by
  simp [localArea,slice,layer_zero]

public lemma row_total (V : ℕ → ℝ) (h : V 0 = 0) (k : ℕ) :
    HasSum (fun w : UnitPoint ↦ if w.val^k = -1 then V k/k else (0:ℝ)) (V k) := by
  rcases k.eq_zero_or_pos with m|m
  · subst k;simp [h]
  have p : 0 < Periods.area k := layer_pos m
  have j := (row k).mul_left (V k/Periods.area k)
  rw [div_mul_cancel₀ _ p.ne'] at j
  apply j.congr_fun
  intro w
  rw [share]
  split
  · field_simp
  simp

public lemma all_rows (H : ↑components) :
    HasSum (fun w : UnitPoint ↦ ∑' k, localShare H k w.val)
      (volume.real (⋃ k, slice H k)) := by
  let g := fun p : ℕ × UnitPoint ↦ localShare H p.1 p.2.val
  have r (k) : HasSum (fun w ↦ g (k,w)) (localArea H k) :=
    row_total (localArea H) (no_constant H) k
  have u : (fun k ↦ ∑' w, g (k,w)) = localArea H := funext fun k ↦ (r k).tsum_eq
  have v : Summable g := (summable_prod_of_nonneg (f:=g)
    (fun i ↦ (localShare_le H _ _).1)).mpr ⟨fun k ↦ (r k).summable,by rw [u];exact
      (local_sum H).1.summable⟩
  have j := v.prod_symm.prod.hasSum
  have e : (∑' w, ∑' k, g (k,w)) = volume.real (⋃ k, slice H k) := by
    rw [← v.prod_symm.tsum_comm]
    change (∑' k, (fun i ↦ ∑' w, g (i,w)) k) = _
    rw [u];exact (local_sum H).1.tsum_eq
  exact e ▸ j

public theorem local_total (H : ↑components) :
    HasSum (fun w : UnitPoint ↦ localAtom H w.val)
      (-2*(volume.real (⋃ k, slice H k):ℂ)) :=
  (Complex.ofRealCLM.hasSum (all_rows H)).mul_left (-2)

end
end MandelbrotArea.Periods.Perturbation
