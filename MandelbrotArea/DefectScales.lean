module

public import MandelbrotArea.FoldAllowance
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
# Exceptional steps have separated logarithmic radii

Later points of the same orbit are among the omitted values. Each
failed target test therefore excludes an entire range of later radii.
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

public lemma Defect.excludes (d : Defect a n i L m) (v : FirstHit a n)
    (s : i < j) (l : j < n) :
    L < |Real.log ‖critical i a‖ - Real.log ‖critical j a‖| := by
  have t := v.earlier j l
  rw [← Real.log_div (norm_ne_zero_iff.mpr (v.earlier _ (by omega))) (norm_ne_zero_iff.mpr t)]
  exact lt_of_not_ge fun e ↦ d.2.1 ⟨critical j a,t,⟨n-j,by omega,by
    rw [stage,Nat.add_sub_of_le l.le,v.hit]⟩,e⟩

public lemma Defect.many (d : Defect a n i L m) :
    ∃ J : Finset ℕ, m < J.card ∧ ∀ j ∈ J, Encounter a a i (2*‖critical i a‖) j := by
  have h := d.2.2
  unfold Sparse at h
  push Not at h
  exact h.imp (fun _ v ↦ v.symm)

public lemma last_large (v : FirstHit a n) (p : 0 < n) :
    1/2 ≤ ‖critical (n-1) a‖ := by
  have s : ‖critical (n-1) a‖^2 = ‖a‖ := by
    have h := v.hit
    rw [← Nat.sub_add_cancel p,critical,add_eq_zero_iff_eq_neg] at h
    simpa using congrArg (fun x : ℂ ↦ ‖x‖) h
  by_contra! e
  have r : ‖a‖ < 1/4 := by
    nlinarith only [s,e,norm_nonneg (critical (n-1) a)]
  have m (j : ℕ) : ‖critical j a‖ ≤ 2*‖a‖ := by
    induction j with
    | zero => change ‖a‖ ≤ _; linarith only [norm_nonneg a]
    | succ i ih =>
      rw [critical]
      apply (norm_add_le _ _).trans
      rw [norm_pow]
      nlinarith only [r,norm_nonneg a,pow_le_pow_left₀ (norm_nonneg _) ih 2]
  have t := norm_pos_iff.mpr (v.earlier (n-1) (by omega))
  nlinarith only [e,s,m (n-1),t]

public lemma Defect.tiny (d : Defect a n i L m) (v : FirstHit a n)
    (p : Real.log 4 ≤ L) : Real.exp L * ‖critical i a‖ < 2 := by
  have b := d.1
  have y := d.excludes v (j:=n-1) (by omega) (by omega)
  have t := norm_pos_iff.mpr (v.earlier i (by omega))
  have u := last_large v (by omega)
  have x : 0 < ‖critical (n-1) a‖ := by linarith only [u]
  have w := (Transverse.Post.of_center v.hit v.earlier).bounded
  rcases lt_abs.mp y with z|z
  · have h := Real.log_le_log t (show ‖critical i a‖ ≤ 4*‖critical (n-1) a‖ by
      linarith only [w i (by omega),u])
    rw [Real.log_mul (by norm_num) x.ne'] at h
    linarith only [h,p,z]
  have h := Real.exp_lt_exp.mpr (show L + Real.log ‖critical i a‖ <
    Real.log ‖critical (n-1) a‖ from by linarith only [z])
  rw [Real.exp_add,Real.exp_log t,Real.exp_log x] at h
  exact h.trans_le (w (n-1) (by omega))

public lemma Defect.drop (d : Defect a n i L m) (v : FirstHit a n)
    (u : i < j) (l : j < n) (p : Real.log 2 ≤ L)
    (t : ‖critical i a‖ < 2 * ‖critical j a‖) :
    Real.exp L * ‖critical i a‖ < ‖critical j a‖ := by
  have b := d.excludes v u l
  have x := norm_pos_iff.mpr (v.earlier i (u.trans l))
  have y := norm_pos_iff.mpr (v.earlier _ l)
  rcases lt_abs.mp b with z|z
  · have e := Real.log_lt_log x t
    rw [Real.log_mul (by norm_num) y.ne'] at e
    linarith only [e,p,z]
  have e := Real.exp_lt_exp.mpr (show L + Real.log ‖critical i a‖ <
    Real.log ‖critical j a‖ from by linarith only [z])
  rwa [Real.exp_add,Real.exp_log x,Real.exp_log y] at e

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
