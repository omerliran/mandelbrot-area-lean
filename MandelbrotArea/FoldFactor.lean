module

public import MandelbrotArea.FoldChart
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
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Each critical pullback doubles the maximum fiber size and costs at most one square root in the radial estimate.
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

@[expose] public def factor (v w t : ℂ) := mobius v ((mobius w t)^2)

public lemma maps {t' : ℂ} (i : v ∈ disk) (j : w ∈ disk) (l : t' ∈ disk) :
    factor v w t' ∈ disk :=
  mapsTo_mobius (mem_ball_zero_iff.mp i)
    (disk_square (mapsTo_mobius (mem_ball_zero_iff.mp j) l))

public lemma two (i : v ∈ disk) (j : w ∈ disk) (a : ℂ) :
    ∃ I : Finset ℂ, I.card ≤ 2 ∧ ∀ t ∈ disk, factor v w t = a → t ∈ I := by
  classical
  obtain ⟨x,e⟩ := IsAlgClosed.exists_pow_nat_eq (mobius v a) (by decide : 0 < 2)
  refine ⟨{mobius w x,mobius w (-x)},(Finset.card_insert_le _ _).trans (by simp),?_⟩
  intro z m y
  rw [← y,factor,mobius_mobius (mem_ball_zero_iff.mp i)
    (mem_ball_zero_iff.mp (disk_square (mapsTo_mobius (mem_ball_zero_iff.mp j) m)))] at e
  have k := mobius_mobius (mem_ball_zero_iff.mp j) (mem_ball_zero_iff.mp m)
  rw [Finset.mem_insert,Finset.mem_singleton]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e.symm with l|l
  · rw [l] at k; exact .inl k.symm
  rw [l] at k; exact .inr k.symm

public lemma pairs (i : v ∈ disk) (j : w ∈ disk) (I : Finset ℂ)
    (m : I.card ≤ 2^n) :
    ∃ J : Finset ℂ, J.card ≤ 2^(n+1) ∧ ∀ t ∈ disk, factor v w t ∈ I → t ∈ J := by
  classical
  choose T l h using two i j
  refine ⟨I.biUnion T,Finset.card_biUnion_le.trans ?_,fun _ a b ↦
    Finset.mem_biUnion.mpr ⟨_,b,h _ _ a rfl⟩⟩
  apply (Finset.sum_le_sum (s:=I) (fun x _ ↦ l x)).trans
  simpa only [Finset.sum_const,smul_eq_mul,pow_succ] using Nat.mul_le_mul_right 2 m

public lemma lift_small (i : v ∈ disk) (j : w ∈ disk) (p : w^2 = v) (l : u ∈ disk) :
    ∃ t ∈ disk, factor v w t = u ∧ ‖t‖^2 ≤ ‖u‖ := by
  obtain ⟨s,h⟩ := IsAlgClosed.exists_pow_nat_eq (mobius v u) (by decide : 0 < 2)
  have b := mem_ball_zero_iff.mp i
  have e := mem_ball_zero_iff.mp j
  have d := mem_ball_zero_iff.mp l
  have k : s ∈ disk := disk_unsquare (by rw [h]; exact mapsTo_mobius b l)
  have y : ‖mobius w s‖ * ‖mobius w (-s)‖ = ‖u‖ := by
    have z : mobius w (-s) = -mobius (-w) s := by
      rw [mobius_def,mobius_def,map_neg,← neg_div]
      congr 1 <;> ring
    rw [z,norm_neg,← mobius_pair,p,h,mobius_mobius b d]
  have r (x : ℂ) (m : x ∈ disk) (t : x^2 = mobius v u) : factor v w (mobius w x) = u := by
    rw [factor,mobius_mobius e (mem_ball_zero_iff.mp m),t,mobius_mobius b d]
  rcases le_total ‖mobius w s‖ ‖mobius w (-s)‖ with q|q
  · exact ⟨_,mapsTo_mobius e k,r s k h,by
      rw [sq]; exact (mul_le_mul_of_nonneg_left q (norm_nonneg _)).trans_eq y⟩
  exact ⟨_,mapsTo_mobius e (Charts.neg_mem k),r _ (Charts.neg_mem k) (by rw [neg_sq,h]),by
    rw [sq]; exact (mul_le_mul_of_nonneg_right q (norm_nonneg _)).trans_eq y⟩

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
