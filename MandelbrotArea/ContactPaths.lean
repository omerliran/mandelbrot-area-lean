module

public import MandelbrotArea.TileContacts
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Separation.Connected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A contact at index i is periodic under the i-th iterate

Follow the translates in increments of i until the first return to
the central index. Their union, omitting the central translate, is
connected. Its intersection with the center is connected and finite,
so the initial and final contacts coincide.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

open Julia

public lemma connected_finite (h : IsPreconnected S) (u : S.Finite) : S.Subsingleton := by
  intro x a y b
  exact by_contra fun d ↦ h.infinite_of_nontrivial ⟨x,a,y,b,d⟩ u

public lemma push (u : x ∈ filled ((quad c)^[q]) U) (i : ℕ) :
    (quad c)^[i] x ∈ tile c q U (i%q) :=
  tile_mod (i:=i) ⟨x,u,rfl⟩

public lemma pushed (u : x ∈ tile c q U i) (n : ℕ) :
    (quad c)^[n] x ∈ tile c q U ((n+i)%q) := tile_mod (tile_add u n)

public lemma contact_path (s : Level c q U V) (d : x ∈ filled ((quad c)^[q]) U)
    (e : x ∈ tile c q U i) (l : i < q) (m : ℕ)
    (v : ∀ k ≤ m, ¬ q ∣ (k+1)*i) :
    ∃ T, Family (body c) T ∧ IsPreconnected T ∧ x ∈ T ∧ (quad c)^[(m+1)*i] x ∈ T ∧
      (filled ((quad c)^[q]) U ∩ T).Finite := by
  let A (m : ℕ) := tile c q U (((m+1)*i)%q)
  have f (k : ℕ) : Family (body c) (A k) := tile_family s (Nat.mod_lt _ s.pos).le
  have p (k : ℕ) : IsPreconnected (A k) := (tile_conn s _).2
  have w (k : ℕ) (a : ¬ q ∣ (k+1)*i) : (filled ((quad c)^[q]) U ∩ A k).Finite :=
    (s.thin _ (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero a)) (Nat.mod_lt _ s.pos)).finite
  induction m with
  | zero =>
    refine ⟨A 0,f _,p _,?_,push d _,w _ (v _ le_rfl)⟩
    simpa [A,Nat.mod_eq_of_lt l] using e
  | succ m ih =>
    obtain ⟨T,b,co,a,u,h⟩ := ih fun _ j ↦ v _ (j.trans (Nat.le_succ _))
    have z : (quad c)^[(m+1)*i] x ∈ A (m+1) := by
      unfold A
      rw [Nat.succ_mul (m+1)]
      exact pushed e _
    refine ⟨T ∪ A (m+1),b.union (f _),co.union _ u z (p _),.inl a,.inr (push d _),?_⟩
    rw [inter_union_distrib_left]
    exact h.union (w _ (v _ le_rfl))

public theorem contact_period (s : Level c q U V) (a : 0 < i) (l : i < q)
    (d : x ∈ filled ((quad c)^[q]) U) (e : x ∈ tile c q U i) :
    (quad c)^[i] x = x := by
  have b : ∃ m : ℕ, q ∣ (m+1)*i :=
    ⟨q-1,by rw [Nat.sub_add_cancel s.pos]; exact dvd_mul_right q i⟩
  let n := Nat.find b
  have t : q ∣ (n+1)*i := Nat.find_spec b
  have p : n ≠ 0 := by
    rintro h
    rw [h,zero_add,one_mul] at t
    exact l.not_ge (Nat.le_of_dvd a t)
  obtain ⟨m,h⟩ := Nat.exists_eq_succ_of_ne_zero p
  rw [h] at t
  have v (k : ℕ) (g : k ≤ m) : ¬ q ∣ (k+1)*i :=
    Nat.find_min b (show k < n from h.symm ▸ Nat.lt_succ_of_le g)
  obtain ⟨T,f,k,u,y,w⟩ := contact_path s d e l m v
  have A : (quad c)^[(m+1)*i] x ∈ filled ((quad c)^[q]) U := by
    have r := pushed e ((m+1)*i)
    rwa [← Nat.succ_mul,Nat.mod_eq_zero_of_dvd t,tile_zero] at r
  have j := connected_finite ((central s).inter s.connected.2 f k) w ⟨A,y⟩ ⟨d,u⟩
  have z := s.common a l d e
  obtain ⟨r,g⟩ := t
  have D : (quad c)^[(m+1+1)*i] x = x := by rw [g,iterate_mul]; exact iterate_fixed z _
  rwa [Nat.succ_mul,add_comm,iterate_add_apply,j] at D

end
end MandelbrotArea.Periods.Renorm.Envelope
