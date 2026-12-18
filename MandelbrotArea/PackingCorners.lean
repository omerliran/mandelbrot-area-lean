module

public import MandelbrotArea.PackingGrid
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
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A corner whose occupants have two earlier separated neighbors
-/

open Set Filter Function Metric
open scoped ComplexConjugate
open scoped Topology Real

namespace MandelbrotArea.Univalent
noncomputable section


variable {f g : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ}


namespace Packing

variable {I J : Finset ℕ}

variable {l k' : Index}

public lemma far_axis {i j : Fin 64} (p : 0 < R) (b : i ∈ extreme) (d : j ∈ extreme)
    (e : i ≠ j) (u : a ∈ Icc (s+i.val*(R/64)) (s+i.val*(R/64)+R/64))
    (v : t ∈ Icc (s+j.val*(R/64)) (s+j.val*(R/64)+R/64)) : 15*R/16 ≤ |a-t| := by
  simp only [extreme,Finset.mem_insert,Finset.mem_singleton] at b d
  rcases b with rfl|rfl <;> rcases d with rfl|rfl <;> try contradiction
  · rw [le_abs]
    right
    norm_num at u v
    linarith
  rw [le_abs]
  left
  norm_num at u v
  linarith

public lemma far (p : 0 < R) (b : l ∈ corners) (d : k' ∈ corners) (e : l ≠ k')
    (u : x ∈ squares (part c R l) (R/64)) (v : y ∈ squares (part c R k') (R/64)) :
    15*R/16 ≤ dist x y := by
  obtain ⟨a,j⟩ := Finset.mem_product.mp b
  obtain ⟨m,o⟩ := Finset.mem_product.mp d
  rw [dist_eq_norm]
  by_cases h : l.1 = k'.1
  · apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im]
    exact far_axis p j o (fun g ↦ e (Prod.ext h g)) u.2 v.2
  apply le_trans _ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re]
  exact far_axis p a m h u.1 v.1

public lemma favor (V : Index → Finset ℕ) (d : Pairwise fun a b ↦ Disjoint (V a) (V b)) :
    ∃ l ∈ corners, ∀ i ∈ V l,
    ∃ a ∈ corners, ∃ b ∈ corners, a ≠ l ∧ b ≠ l ∧ a ≠ b ∧
      ∃ j ∈ V a, ∃ k ∈ V b, j < i ∧ k < i := by
  classical
  by_cases h : ∀ a ∈ corners, (V a).Nonempty
  · let W (a : Index) := if v : a ∈ corners then (V a).min' (h a v) else 0
    have m (a) (v : a ∈ corners) : W a ∈ V a := by
      rw [show W a = _ from dite_eq_left v]
      exact Finset.min'_mem _ _
    obtain ⟨l,e,u⟩ := corners.exists_max_image W (Finset.card_pos.mp (by rw [corners_card]; decide))
    have t (i : ℕ) (r : i ∈ V l) : W l ≤ i := by
      unfold W
      rw [dite_eq_left e]
      exact Finset.min'_le _ _ r
    have j : 1 < (corners.erase l).card := by
      rw [Finset.card_erase_of_mem e,corners_card]; decide
    obtain ⟨a,r,b,s,f⟩ := Finset.one_lt_card.mp j
    obtain ⟨q,n⟩ := Finset.mem_erase.mp r
    obtain ⟨z,o⟩ := Finset.mem_erase.mp s
    refine ⟨l,e,fun i g ↦ ⟨a,n,b,o,q,z,f,_,m a n,_,m b o,?_,?_⟩⟩
    · exact lt_of_le_of_ne ((u a n).trans (t i g)) fun eq ↦
        Finset.disjoint_left.mp (d q) (m a n) (eq.symm ▸ g)
    exact lt_of_le_of_ne ((u b o).trans (t i g)) fun eq ↦
      Finset.disjoint_left.mp (d z) (m b o) (eq.symm ▸ g)
  push Not at h
  obtain ⟨l,e,t⟩ := h
  exact ⟨l,e,fun i g ↦ by rw [t] at g; exact (Finset.notMem_empty _ g).elim⟩

end Packing

end
end MandelbrotArea.Univalent
