module

public import MandelbrotArea.LateAccessBasic
import MandelbrotArea.FiniteExteriorLabels

/-!
# The labels of a coherent sequence of rays

A full turn encounters each label once. Two rays at distinct residues
can therefore meet only at positive times.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m d : ℕ} {x z : ℂ} {P : ℂ ≃ₜ ℂ} {β : ℕ → C(ℝ,ℂ)}

public theorem Rays.distinct (h : Rays m x P β) (w : Cycles m x P) (i : ℕ)
    (p : 0 < d) (q : d ≤ m) : β i 0 ≠ β (d+i) 0 := by
  intro e
  obtain ⟨k,a,b⟩ := (h.marked i).start
  have t := h.project i d (le_refl (0:ℝ))
  rw [Nat.add_comm i d,← e,← b,w.iterate_label a] at t
  have u := w.distinct (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos m))) a t
  by_cases v : k+d < m+1
  · rw [Nat.mod_eq_of_lt v] at u
    omega
  rw [Nat.mod_eq_sub_mod (by omega : m+1 ≤ k+d),
    Nat.mod_eq_of_lt (by omega : k+d-(m+1) < m+1)] at u
  omega

public theorem Rays.all (h : Rays m x P β) (w : Cycles m x P) (i : ℕ)
    (v : z ∈ labels m x) : ∃ j ≤ m, β (j+i) 0 = z := by
  obtain ⟨k,a,rfl⟩ := v
  obtain ⟨l,b,e⟩ := (h.marked i).start
  have choose : ∃ j ≤ m, (k+j)%(m+1) = l := by
    by_cases p : k ≤ l
    · exact ⟨l-k,by omega,by rw [Nat.add_sub_of_le p,Nat.mod_eq_of_lt (Nat.lt_succ_of_le b)]⟩
    refine ⟨l+(m+1)-k,by omega,?_⟩
    rw [Nat.add_sub_of_le (by omega : k ≤ l+(m+1)),Nat.add_mod_right,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le b)]
  obtain ⟨j,p,t⟩ := choose
  refine ⟨j,p,?_⟩
  have eq : (P ∘ quad x)^[j] (β (j+i) 0) = (P ∘ quad x)^[j] ((quad x)^[k] 0) := by
    rw [Nat.add_comm j i,h.project i j le_rfl,w.iterate_label a,t,e]
  have u := congrArg ((P ∘ quad x)^[m+1-j]) eq
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega : j ≤ m+1),
    w.period (h.marked (j+i)).start,w.period ⟨k,a,rfl⟩] at u
  exact u

public theorem Rays.positive (h : Rays m x P β) (w : Cycles m x P)
    (p : 0 < d) (q : d ≤ m) {z : ℝ × ℝ} (v : z ∈ meetings (β 0) (β d)) :
    0 < z.1 ∧ 0 < z.2 := by
  obtain ⟨a,b,e⟩ := v
  rcases a.eq_or_lt with u | u
  · rw [← u] at e
    rcases b.eq_or_lt with t | t
    · rw [← t] at e
      exact (h.distinct w 0 p q e).elim
    exact ((h.marked d).avoid _ t (e ▸ (h.marked 0).start)).elim
  refine ⟨u,b.lt_of_ne ?_⟩
  intro t
  rw [← t] at e
  exact (h.marked 0).avoid _ u (e.symm ▸ (h.marked d).start)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
