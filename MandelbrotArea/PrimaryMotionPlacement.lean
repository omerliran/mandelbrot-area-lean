module

public import MandelbrotArea.PrimaryMotionBasic
import MandelbrotArea.PrimaryMotionMove
import MandelbrotArea.PrimaryMotionNear
import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Simultaneous placement along a short parameter path

Compose the motions of the individual labels. Each motion is supported
away from the entire tracks of the other labels. Continuity and finite
separation suffice for the construction along all short segments.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m : ℕ} {x : ℂ} {r : ℝ} {α : I → ℂ}

/-- Add one label at a time, keeping the unplaced initial points fixed. -/
private lemma compose_labels (a : ℕ → I → ℂ)
    (move : ∀ i ≤ m, ∃ B : I → ℂ ≃ₜ ℂ, Motion B ∧ B 0 = Homeomorph.refl ℂ ∧
      (∀ t, B t (a i 0) = a i t) ∧ ∀ t, ∀ j ≤ m, i ≠ j → ∀ u, B t (a j u) = a j u)
    (n : ℕ) (h : n ≤ m + 1) :
    ∃ B : I → ℂ ≃ₜ ℂ, Motion B ∧ B 0 = Homeomorph.refl ℂ ∧
      (∀ t, ∀ i < n, B t (a i 0) = a i t) ∧ ∀ t, ∀ j ≤ m, n ≤ j → B t (a j 0) = a j 0 := by
  induction n with
  | zero =>
    exact ⟨fun _ => Homeomorph.refl ℂ,⟨continuous_snd,continuous_snd⟩,rfl,
      fun _ _ hi => (Nat.not_lt_zero _ hi).elim,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have hn := Nat.le_of_succ_le_succ h
    obtain ⟨A,u,a₀,placed,rest⟩ := ih (Nat.le_succ_of_le hn)
    obtain ⟨B,v,b₀,step,fix⟩ := move n hn
    refine ⟨fun t => (A t).trans (B t),
      ⟨v.direct.comp (continuous_fst.prodMk u.direct),
        u.back.comp (continuous_fst.prodMk v.back)⟩,?_,?_,?_⟩
    · change (A 0).trans (B 0) = _
      rw [a₀,b₀]
      rfl
    · intro t i p
      rw [Homeomorph.trans_apply]
      rcases (Nat.le_of_lt_succ p).eq_or_lt with rfl | q
      · rw [rest t _ hn le_rfl,step]
      · rw [placed t _ q,fix t i (q.le.trans hn) q.ne' t]
    · intro t j p q
      rw [Homeomorph.trans_apply,rest t j p (Nat.le_of_succ_le q),fix t j p
        (Nat.ne_of_lt q) 0]

public theorem place_motion (p : Continuous α) (rpos : 0 < r)
    (sep : ∀ i ≤ m, ∀ j ≤ m, i ≠ j → Disjoint (closedBall ((quad (α 0))^[i] 0) r)
      (closedBall ((quad (α 0))^[j] 0) r))
    (near : ∀ i ≤ m, ∀ t, dist ((quad (α t))^[i] 0) ((quad (α 0))^[i] 0) < r) :
    ∃ B : I → ℂ ≃ₜ ℂ, Motion B ∧ B 0 = Homeomorph.refl ℂ ∧
      ∀ t, Places m (α 0) (α t) (B t) := by
  obtain ⟨B,q,e,done,_⟩ := compose_labels (fun i t => (quad (α t))^[i] 0) (m := m)
    (by
      intro i hi
      obtain ⟨B,q,e,step,fix⟩ := one_motion rpos ((label_cont i).comp p) (near i hi)
      refine ⟨B,q,e,step,?_⟩
      intro t j hj ne u
      exact fix t _ fun hu => disjoint_left.mp (sep i hi j hj ne) hu
        (ball_subset_closedBall (near j hj u))) (m + 1) le_rfl
  exact ⟨B,q,e,fun t i hi => done t i (Nat.lt_succ_of_le hi)⟩

public theorem place_near
    (d : ∀ {i j : ℕ}, i ≤ m → j ≤ m → (quad x)^[i] 0 = (quad x)^[j] 0 → i = j) :
    ∀ᶠ y in 𝓝 x, ∃ B : I → ℂ ≃ₜ ℂ, Motion B ∧ B 0 = Homeomorph.refl ℂ ∧
      ∀ t : I, Places m x (x + (t.val : ℂ) * (y - x)) (B t) := by
  have small : ∀ᶠ r : ℝ in 𝓝 0, ∀ i ≤ m, ∀ j ≤ m, i ≠ j →
      Disjoint (closedBall ((quad x)^[i] 0) r) (closedBall ((quad x)^[j] 0) r) := by
    refine (eventually_all_finite (finite_Iic m)).mpr fun i hi =>
      (eventually_all_finite (finite_Iic m)).mpr fun j hj => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ ne => (ne e).elim
    have h := dist_pos.mpr (mt (d hi hj) e)
    filter_upwards [eventually_lt_nhds (half_pos h)] with r hr _
    exact closedBall_disjoint_closedBall ((add_lt_add hr hr).trans_eq (add_halves _))
  obtain ⟨r,pr,separated⟩ := (eventually_mem_nhdsWithin.and
    (small.filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have near : ∀ᶠ z in 𝓝 x, ∀ i ≤ m, dist ((quad z)^[i] 0) ((quad x)^[i] 0) < r :=
    (eventually_all_finite (finite_Iic m)).mpr fun i _ =>
      (label_cont i).continuousAt.eventually (ball_mem_nhds _ pr)
  filter_upwards [travel_near (show {z | ∀ i ≤ m,
    dist ((quad z)^[i] 0) ((quad x)^[i] 0) < r} ∈ 𝓝 x from near)] with y hy
  have z := travel_start x y
  have placed := place_motion (m := m) (travel_cont x y) pr (by rwa [z]) (by
    rw [z]
    exact fun i hi t => hy t i hi)
  rw [z] at placed
  exact placed

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
