module

public import MandelbrotArea.SurgerySegment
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
# Every exact block contact in a lifted segment yields a component of compatible period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Terminal

variable {K T W D : Set ℂ} {q : ℕ} {η : ℝ}


public lemma divides (h : Level x q S D) (e : point x 0 n = 0) : q ∣ n := by
  by_contra d
  have p : 0 < n%q := Nat.pos_of_ne_zero fun k ↦ d (Nat.dvd_of_mod_eq_zero k)
  have t := Nat.mod_lt n h.pos
  have y := h.visit n
  rw [← point,e] at y
  have b : IsPeriodicPt (quad x) q 0 := h.common p t h.critical y
  have z := (b.iterate_mod_apply n).trans e
  obtain ⟨i,r⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  obtain ⟨_,_,v⟩ := h.restriction.charts
  rw [r,zero_start] at z
  exact orbit_nonzero v.nonzero (show i < k by omega) z

public lemma Trace.level (h : Trace c q S m E) (a : Perturb.Fixed c q U S η)
    (d : 1 < q) (t : x ∈ E) (y : x ∈ ball c η)
    (p : 0 < i) (l : i ≤ m) (e : point x 0 (i*q) = 0) :
    ∃ D, closure U ⊆ D ∧ Level x q S D := by
  obtain ⟨D,b,j⟩ := a.vary x y
  refine ⟨D,b,Envelope.level d j ?_⟩
  have s : IsPeriodicPt ((quad x)^[q]) i 0 := by
    change ((quad x)^[q])^[i] 0 = 0
    rwa [← iterate_mul,mul_comm q]
  intro n
  rw [← s.iterate_mod_apply,← iterate_mul,mul_comm q]
  exact h.past _ ((Nat.mod_lt _ p).trans_le l) x t

public theorem Trace.contact (h : Trace c q S m E) (a : Perturb.Fixed c q U S η)
    (d : 1 < q) (t : x ∈ E) (y : x ∈ ball c η)
    (p : 0 < i) (l : i ≤ m) (e : point x 0 (i*q) = 0) :
    (∃ D, closure U ⊆ D ∧ Level x q S D) ∧
    ∃ V : ↑components, (central V).val = x ∧ q ∣ period V ∧ period V ∣ i*q := by
  have b := h.level a d t y p l e
  refine ⟨b,?_⟩
  obtain ⟨_,_,j⟩ := b
  obtain ⟨n,g⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos p j.pos).ne'
  rw [g,point,zero_start] at e
  obtain ⟨V,rfl,k⟩ := Visits.LocalSize.hit e
  exact ⟨V,rfl,divides j (Tower.central_point V),g.symm ▸ k⟩

end Terminal

end
end MandelbrotArea.Periods.Surgery
