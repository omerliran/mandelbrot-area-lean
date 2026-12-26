module

public import MandelbrotArea.StationaryExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Triangle defects along one or two inverse paths

At each step the difference of consecutive pullbacks is precisely the
contribution of the other child. Summing the norms of these differences
accounts for every step, including the last one. Two distinct paths
separate at a child whose mass is already in the first path's sum.
-/

namespace MandelbrotArea.Periods.Stationary
noncomputable section

/-- An inverse path, with the derivatives of its partial lifts. -/
public structure PullPath (c : ℂ) (Q : ℂ → ℂ) (m : ℕ) (x D : ℕ → ℂ) : Prop where
  step : ∀ j < m, x j = quad c (x (j+1))
  slope : ∀ j < m, D j = 2*x (j+1)*D (j+1)
  transfer : ∀ j < m, Q (x (j+1)) + Q (-x (j+1)) = (2*x (j+1))^2 * Q (x j)

@[expose] public def pathValue (Q : ℂ → ℂ) (x D : ℕ → ℂ) (j : ℕ) :=
  (D j)^2 * Q (x j)

@[expose] public def pathCost (Q : ℂ → ℂ) (x D : ℕ → ℂ) (m : ℕ) :=
  ∑ j ∈ Finset.range m, ‖D (j+1)‖^2 * loss Q (x (j+1))

namespace PullPath

variable {c : ℂ} {Q : ℂ → ℂ} {m j k : ℕ} {x D y F : ℕ → ℂ} (p : PullPath c Q m x D)
include p

/-- The difference is the pullback carried by the omitted child. -/
public lemma omitted (hj : j < m) :
    pathValue Q x D j - pathValue Q x D (j+1) = (D (j+1))^2 * Q (-x (j+1)) := by
  rw [sub_eq_iff_eq_add',pathValue,pathValue,← mul_add,p.transfer j hj,p.slope j hj]
  ring

private lemma balance (hj : j < m) :
    ‖pathValue Q x D (j+1)‖ - ‖pathValue Q x D j‖ +
      ‖pathValue Q x D j - pathValue Q x D (j+1)‖ =
      ‖D (j+1)‖^2 * loss Q (x (j+1)) := by
  rw [p.omitted hj,pathValue,pathValue,p.slope j hj,loss,p.transfer j hj]
  simp only [norm_mul,norm_pow]
  ring

/-- The total variation is the exact difference of the initial and final
masses plus the sum of the triangle defects along the path. -/
public theorem variation :
    ‖pathValue Q x D m‖ +
      (∑ i ∈ Finset.range m, ‖pathValue Q x D i - pathValue Q x D (i+1)‖) =
    ‖pathValue Q x D 0‖ + pathCost Q x D m := by
  have h := Finset.sum_congr (s₁ := Finset.range m) rfl
    (fun i hi ↦ p.balance (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i ↦ ‖pathValue Q x D i‖)] at h
  unfold pathCost
  linarith only [h]

/-- Any initial segment can be compared to the starting differential
while the mass term still uses the full length. -/
public theorem partial_le (hk : k ≤ m) :
    ‖pathValue Q x D m‖ + ‖pathValue Q x D 0 - pathValue Q x D k‖ ≤
      ‖pathValue Q x D 0‖ + pathCost Q x D m := by
  rw [← p.variation,← Finset.sum_range_sub' (pathValue Q x D) k]
  apply add_le_add le_rfl
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    (fun _ _ _ ↦ norm_nonneg _)

public theorem one :
    ‖pathValue Q x D m‖ + ‖pathValue Q x D 0 - pathValue Q x D m‖ ≤
      ‖pathValue Q x D 0‖ + pathCost Q x D m :=
  p.partial_le le_rfl

private lemma fork (r : PullPath c Q m y F) (start : x 0 = y 0) (initial : D 0 = F 0)
    (distinct : x m ≠ y m) (nz : ∀ j < m, x (j+1) ≠ 0) :
    ∃ j < m, y (j+1) = -x (j+1) ∧ F (j+1) = -D (j+1) := by
  have walk (k : ℕ) (hk : k ≤ m) :
      (x k = y k ∧ D k = F k) ∨
      ∃ j < m, y (j+1) = -x (j+1) ∧ F (j+1) = -D (j+1) := by
    induction k with
    | zero => exact Or.inl ⟨start,initial⟩
    | succ j ih =>
      obtain ⟨a,b⟩ | found := ih (Nat.le_of_succ_le hk)
      · have equalSq : y (j+1)^2 = x (j+1)^2 :=
          add_right_cancel (show quad c (y (j+1)) = quad c (x (j+1)) from
            (r.step j hk).symm.trans (a.symm.trans (p.step j hk)))
        have slopes := (r.slope j hk).symm.trans (b.symm.trans (p.slope j hk))
        have nonzero := mul_ne_zero (two_ne_zero (α := ℂ)) (nz j hk)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp equalSq with same | opposite
        · rw [same] at slopes
          exact Or.inl ⟨same.symm,(mul_left_cancel₀ nonzero slopes).symm⟩
        · rw [opposite,mul_neg,neg_mul] at slopes
          refine Or.inr ⟨j,hk,opposite,mul_left_cancel₀ nonzero ?_⟩
          rw [mul_neg]
          exact neg_eq_iff_eq_neg.mp slopes
      · exact Or.inr found
  exact (walk m le_rfl).resolve_left (fun h ↦ distinct h.1)

/-- At the fork the second path takes the omitted child of the first.
Only the first path needs a nonvanishing condition. -/
public theorem two (r : PullPath c Q m y F) (start : x 0 = y 0) (initial : D 0 = F 0)
    (distinct : x m ≠ y m) (nz : ∀ j < m, x (j+1) ≠ 0) :
    ‖pathValue Q x D m‖ + ‖pathValue Q y F m‖ ≤
      ‖pathValue Q x D 0‖ + pathCost Q x D m + pathCost Q y F m := by
  obtain ⟨j,hj,a,b⟩ := p.fork r start initial distinct nz
  have child : pathValue Q x D j - pathValue Q x D (j+1) = pathValue Q y F (j+1) := by
    rw [p.omitted hj,pathValue,b,a,neg_sq]
  have charge :
      ‖pathValue Q x D m‖ + ‖pathValue Q y F (j+1)‖ ≤
        ‖pathValue Q x D 0‖ + pathCost Q x D m := by
    rw [← p.variation,← child]
    exact add_le_add le_rfl (Finset.single_le_sum
      (f := fun i ↦ ‖pathValue Q x D i - pathValue Q x D (i+1)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hj))
  linarith only [charge,r.partial_le (k := j+1) hj,
    norm_sub_norm_le (pathValue Q y F 0) (pathValue Q y F (j+1))]

end PullPath

end
end MandelbrotArea.Periods.Stationary
