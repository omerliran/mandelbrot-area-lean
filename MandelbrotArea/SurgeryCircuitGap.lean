module

public import MandelbrotArea.SurgeryCircuitContact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A vacant annulus in a parameter disk with few centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

public lemma card_le_mass (u : I ⊆ cutoff n) :
    I.card ≤ mass n I := by
  have w : ∀ V ∈ I, 1 ≤ n/period V := fun V h ↦
    Nat.div_pos (mem_cutoff.mp (u h)) (period_pos V)
  calc
    I.card = ∑ _ ∈ I, (1:ℕ) := by simp
    _ ≤ _ := Finset.sum_le_sum w

public lemma vacant (p : 0 < R) (v : mass n (near c n (4^(m+1)*R)) ≤ m) :
    ∃ j ≤ m, Gap c n (4^j*R) := by
  by_contra! h
  have y (j : Fin (m+1)) : ∃ V : ↑components, period V ≤ n ∧
      4^j.val*R < dist c (central V).val ∧ dist c (central V).val < 4^(j.val+1)*R := by
    by_contra! z
    refine h j.val (Nat.le_of_lt_succ j.isLt) ⟨by positivity,fun V w ↦ ?_⟩
    apply or_iff_not_imp_left.mpr
    intro u
    have a := z V w (lt_of_not_ge u)
    rw [pow_succ] at a
    linarith only [a]
  choose F e using y
  have a (j : Fin (m+1)) : F j ∈ near c n (4^(m+1)*R) := by
    refine mem_near.mpr ⟨(e j).1,(e j).2.2.le.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) j.isLt) p.le
  have b (i j : Fin (m+1)) (k : i < j) :
      dist c (central (F i)).val < dist c (central (F j)).val := by
    apply (e i).2.2.trans_le
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (show i.val+1 ≤ j.val from k)) p.le).trans (e j).2.1.le
  have l : Injective (fun j ↦ (⟨F j,a j⟩ : ↥(near c n (4^(m+1)*R)))) := by
    intro i j s
    have d : F i = F j := congrArg Subtype.val s
    exact le_antisymm (le_of_not_gt (fun k ↦ (b j i k).ne (by rw [d])))
      (le_of_not_gt (fun k ↦ (b i j k).ne (by rw [d])))
  have z := Fintype.card_le_of_injective _ l
  rw [Fintype.card_fin,Fintype.card_coe] at z
  exact (Nat.not_succ_le_self m) (z.trans ((card_le_mass (near_sub _ _ _)).trans v))

public lemma Gap.sphere_subset (j : i ≤ m) (p : 0 < R) :
    Metric.sphere c (2*(4^i*R)) ⊆ closedBall c (4^(m+1)*R) := by
  intro x h
  rw [mem_closedBall,mem_sphere.mp h,pow_succ]
  have z := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) j) p.le
  linarith only [z,show 0 ≤ 4^m * R by positivity]

end Circuit

end
end MandelbrotArea.Periods.Surgery
