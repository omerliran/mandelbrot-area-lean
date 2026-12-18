module

public import MandelbrotArea.RecordFour
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Excluding real centers of period greater than four to the right of −11/8
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

variable {b s x y : ℝ}

public theorem barrier {S : Set ℝ} (h : 0 ∈ S)
    (p : ∀ i, Q t i ∈ S → ∃ j, i < j ∧ Q t j ∈ S ∧ ∀ k, i < k → k ≤ j → Q t k ≠ 0) :
    ∀ k, 0 < k → Q t k ≠ 0 := by
  intro k v
  suffices g : ∀ m i, k ≤ i+m → i < k → Q t i ∈ S → Q t k ≠ 0 by
    exact g k 0 (by omega) v (by rwa [Q_zero])
  intro m
  induction m with
  | zero => intro i a b;omega
  | succ m ih =>
    intro i a b d
    obtain ⟨j,u,l,r⟩ := p i d
    rcases le_or_gt k j with z|z
    · exact r k b z
    exact ih j (by omega) z l

public lemma four_high (h : (5:ℝ)/4 ≤ s) (v : s ≤ 11/8) (e : b = s^2-s)
    (d : 0 < (s-b^2)^2-s) : ∀ k, 0 < k → Q (-s) k ≠ 0 := by
  obtain ⟨j,k,_⟩ := four_bounds h v e
  apply barrier (S := Icc 0 b) ⟨le_rfl,by linarith⟩
  intro i a
  obtain ⟨m,u⟩ := a
  have w : (Q (-s) i)^2 ≤ b^2 := by nlinarith
  have y : b^2 < s := by nlinarith
  have p : Q (-s) (i+1) < 0 := by rw [Q_next];linarith
  have g : 0 < Q (-s) (i+2) := by
    rw [Q_next,Q_next]
    have z := pow_le_pow_left₀ (sub_nonneg.mpr y.le) (sub_le_sub_left w s) 2
    linarith only [z,d]
  refine ⟨i+2,by omega,⟨g.le,?_⟩,?_⟩
  · rw [Q_next,Q_next]
    have z := pow_le_pow_left₀ (by linarith : 0 ≤ s-(Q (-s) i)^2)
      (sub_le_self _ (sq_nonneg _)) 2
    linarith only [z,e]
  intro l a b
  rcases (show l = i+1 ∨ l = i+2 by omega) with rfl|rfl
  · exact p.ne
  exact g.ne'

public lemma four_low (h : (5:ℝ)/4 ≤ s) (v : s ≤ 11/8) (e : b = s^2-s)
    (d : (s-b^2)^2-s < 0) : ∀ k, 0 < k → Q (-s) k ≠ 0 := by
  obtain ⟨_,_,k⟩ := four_bounds h v e
  apply barrier (S := Icc ((s-b^2)^2-s) 0) ⟨d.le,le_rfl⟩
  intro i a
  obtain ⟨m,u⟩ := a
  have w : |Q (-s) i| ≤ 3/20 := abs_le.mpr ⟨by linarith,by linarith⟩
  have g : Q (-s) (i+2) = (Q (-s) i^2-s)^2-s := by simp only [Q_next];ring
  obtain ⟨r,l,_,o⟩ := two_bounds h v e w g
  have y : Q (-s) (i+1) < 0 := by
    rw [Q_next]
    have z := abs_le.mp w
    nlinarith only [z.1,z.2,h]
  have p : Q (-s) (i+3) < 0 := by
    rw [Q_next]
    nlinarith only [o,r,l]
  obtain ⟨f,j⟩ := return_four h v e w g
  rw [show (s-Q (-s) (i+2)^2)^2-s = Q (-s) (i+4) by rw [Q_next _ (i+3),Q_next _ (i+2)];ring] at f j
  have z : Q (-s) (i+4) < 0 := by
    have a : Q (-s) i^2 ≤ ((s-b^2)^2-s)^2 := by
      rw [sq_le_sq,abs_of_nonpos u,abs_of_neg d]
      linarith
    linarith only [j,a,mul_neg_of_neg_of_pos d (show 0 < 1+20/3*((s-b^2)^2-s) by linarith)]
  refine ⟨i+4,by omega,⟨f,z.le⟩,?_⟩
  intro l a b
  rcases (show l = i+1 ∨ l = i+2 ∨ l = i+3 ∨ l = i+4 by omega) with rfl|rfl|rfl|rfl
  · exact y.ne
  · exact r.ne'
  · exact p.ne
  exact z.ne

public lemma center_bound (w : Hit a q) (p : 4 < q) : a < -(11/8:ℝ) := by
  have l := center_parameter w (by omega)
  by_contra! u
  let s := -a
  have h : 5/4 ≤ s := by unfold s;linarith
  have v : s ≤ 11/8 := by unfold s;linarith
  have e : -s = a := neg_neg a
  let b := s^2-s
  have j : (s-b^2)^2-s = Q a 4 := by
    rw [← e]
    simp only [Q_next,Q_zero,b]
    ring
  have r : Q (-s) q = 0 := e.symm ▸ w.vanishes
  rcases lt_trichotomy ((s-b^2)^2-s) 0 with k|k|k
  · exact four_low h v rfl k q w.pos r
  · exact w.first 4 (by omega) p (j.symm.trans k)
  exact four_high h v rfl k q w.pos r

public theorem parameter (w : Row c q) (p : 4 < q)
    (u : t ∈ Icc c w.record.root) : 11/8 ≤ -t := by
  have l := center_bound w.record.hit p
  linarith [u.2]

end Records

end
end MandelbrotArea.Rigidity.Segment
