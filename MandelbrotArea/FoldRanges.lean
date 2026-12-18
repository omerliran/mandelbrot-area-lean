module

public import MandelbrotArea.DefectScales
public import MandelbrotArea.FoldDichotomy
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The cost of repeated exceptional steps in the radius of the orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Preimages

public lemma separated_range (h : ℕ → ℝ) (b : ∀ i ∈ J, B ≤ h i)
    (u : ∀ i ∈ J, h i < A)
    (s : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → L < |h i - h j|) (t : J.Nonempty) :
    B + ((J.card:ℝ)-1)*L < A := by
  induction J using Finset.strongInductionOn generalizing B with
  | _ J ih =>
    obtain ⟨i,y,m⟩ := J.exists_min_image h t
    have f := b i y
    have k := u i y
    have z := Finset.card_erase_add_one y
    by_cases w : (J.erase i).Nonempty
    · have p (j) (v : j ∈ J.erase i) : B+L ≤ h j := by
        obtain ⟨d,a⟩ := Finset.mem_erase.mp v
        have e := s j a i y d
        rw [abs_of_nonneg (sub_nonneg.mpr (m j a))] at e
        linarith
      have v := Finset.erase_subset i J
      have r := ih _ (Finset.erase_ssubset y) p (fun _ j ↦ u _ (v j))
        (fun _ j _ a ↦ s _ (v j) _ (v a)) w
      rw [← z,Nat.cast_add,Nat.cast_one]
      linarith only [r]
    rw [Finset.not_nonempty_iff_eq_empty.mp w,Finset.card_empty,zero_add] at z
    simpa [← z] using f.trans_lt k

public theorem log_range (v : FirstHit a n) (p : Real.log 4 ≤ L) (t : J.Nonempty)
    (u : ∀ i ∈ J, Defect a n i L m) :
    (J.card:ℝ)*L < Real.log (8 * ‖dyn a n‖) := by
  have r := norm_pos_iff.mpr v.regular
  have s (i) (w : i ∈ J) : i < n := by have := (u i w).1; omega
  have g (i) (w : i ∈ J) : Real.log (1/(4*‖dyn a n‖)) ≤ Real.log ‖critical i a‖ :=
    Real.log_le_log (by positivity) (v.clear i (s i w))
  have h (i) (w : i ∈ J) : Real.log ‖critical i a‖ < Real.log 2 - L := by
    have e := Real.log_lt_log (mul_pos (Real.exp_pos L)
      (norm_pos_iff.mpr (v.earlier i (s i w)))) ((u i w).tiny v p)
    rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr (v.earlier i (s i w))),Real.log_exp] at e
    linarith
  have d := separated_range (L:=L) (fun i ↦ Real.log ‖critical i a‖) g h (fun i y j k o ↦ by
    rcases o.lt_or_gt with z|z
    · exact (u i y).excludes v z (s j k)
    rw [abs_sub_comm]
    exact (u j k).excludes v z (s i y)) t
  rw [Real.log_div (by norm_num) (by positivity),Real.log_one] at d
  rw [show 8 * ‖dyn a n‖ = 2 * (4*‖dyn a n‖) by ring,Real.log_mul (by norm_num) (by positivity)]
  linarith only [d]

/-- Read the exceptional indices at each selected center. -/
public theorem concentrated {k : ℕ} (w : a ∈ Concentrated c H δ L m k) (p : Real.log 4 ≤ L) :
    ∃ J : Finset ℕ, k < J.card ∧ (∀ i ∈ J, Defect a (period H-1) i L m) ∧
      (J.card:ℝ)*L < Real.log (8 * ‖dyn a (period H-1)‖) := by
  have h := w.2.2
  unfold Allowance at h
  push Not at h
  obtain ⟨J,t,v⟩ := h
  exact ⟨J,v,t,log_range w.2.1 p (Finset.card_pos.mp (by omega)) t⟩

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
