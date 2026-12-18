module

public import MandelbrotArea.InverseRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Real coverage with no hypothesis on the sizes of the defining charts

The uniform dynamical estimate removes the multiplier assumption. A
second criterion uses both real visits per phase, including the farther
one, to supply the needed inverse radius.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c k : ℝ} {q : ℕ}

@[expose] public def Gap (c : ℝ) (q : ℕ) :=
  ∃ k : ℝ, 1 < k ∧ (∀ i, 0 < i → i < q → k*|Q c q| ≤ far c q i) ∧
    4096 * (weights (c:ℂ) (q-1))^2 <
      (k-1) * ‖∑ i ∈ Finset.range q, (dyn (c:ℂ) i)⁻¹‖^2

namespace Row

variable (r : Row c q)
include r

public lemma dynamical : dyn (c:ℂ) (q-1) ≠ 0 := by
  obtain ⟨_,_,_,_,a,_⟩ := r.charts
  exact a.nonzero

public lemma disk :
    Protected (c:ℂ) (q-1) (allowed (c:ℂ) (q-1) (3/20*|Q c q|)) (3/20*|Q c q|) := by
  obtain ⟨_,_,_,_,a,e⟩ := r.charts
  rw [← e]
  exact a.parameter_disk

public theorem gap_center (g : Gap c q) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ 16512^2 := by
  obtain ⟨k,a,b,t⟩ := g
  have l : Deep (c:ℂ) (q-1) (k*|Q c q|-‖critical (q-1) (c:ℂ)‖) := by
    rw [deep_iff r.dynamical,r.value,Complex.norm_real,Real.norm_eq_abs,Nat.sub_add_cancel r.pos]
    linarith [mul_lt_mul_of_pos_left t (abs_pos.mpr (r.nonzero _ r.pos))]
  obtain ⟨C,p,_,h⟩ := (r.pullback a b).find l (r.infinite.infinite.no_center _)
  rw [Nat.sub_add_cancel r.pos] at p h
  exact ⟨C,p,h.trans (pow_le_pow_left₀ (by positivity) (by linarith [r.multiplier.2]) _)⟩

public theorem center (g : Return.Pass (c:ℂ) (q-1) ∨ Gap c q) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ 16512^2 := by
  rcases g with h|h
  · obtain ⟨C,p,l⟩ := h.at_parameter
    rw [Nat.sub_add_cancel r.pos] at p l
    exact ⟨C,p,l.trans (pow_le_pow_left₀ (by positivity) (by linarith [r.multiplier.2]) _)⟩
  · exact r.gap_center h

end Row

public theorem coverage (h : ∃ᶠ q : ℕ in atTop, HasLevel (c:ℂ) q ∧
    (Return.Pass (c:ℂ) (q-1) ∨ Gap c q)) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  have u : UnboundedLevels (c:ℂ) := h.mono (fun _ t ↦ t.1)
  obtain ⟨q,m,g⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose C k b using fun j ↦ (show Row c (q j) from ⟨u,Or.inr (g j).1⟩).center (g j).2
  have i : Injective C := fun _ _ e ↦
    m.injective ((k _).symm.trans ((congrArg period e).trans (k _)))
  exact ⟨u.infinite.exceptional_mem,ample_of_scores C i (by positivity : (0:ℝ) < 16512^2) fun j ↦
    (b j).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

end RealBounds

end
end MandelbrotArea.Periods.Renorm
