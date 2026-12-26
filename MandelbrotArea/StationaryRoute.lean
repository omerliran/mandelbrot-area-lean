module

public import MandelbrotArea.StationaryMotion
public import MandelbrotArea.StationaryCircuit
import Mathlib.Tactic.Positivity

/-!
# Transport to the alternate inverse branch

Truncating all three lifts at the same depth preserves the joins. The
two stem traversals and the intervening path have uniform motion bounds
independent of that depth. The last stem is traversed backwards.
-/

open Set Metric Function

namespace MandelbrotArea.Periods.Stationary
noncomputable section

local notation "I" => Icc (0 : ℝ) 1

/-- Every partial node of a lifted path is itself a lift. -/
public lemma Along.truncate {a c : ℂ} {r : ℝ} {m l : ℕ} {γ x : ℝ → ℂ}
    (h : Along c m a r γ x) (hl : l ≤ m) :
    Along c l a r γ (fun t ↦ point c (x t) (m-l)) := by
  refine ⟨(Renorm.iterate_entire c (m-l)).continuousOn.comp h.1 (mapsTo_univ _ _), ?_⟩
  intro t ht
  rw [← h.2 t ht]
  unfold point
  rw [← iterate_add_apply, Nat.add_sub_of_le hl]

/-- Concatenating two estimates costs the product of their scale factors
plus the allowance for displacement on the first leg. -/
private lemma chain {D : ℂ → ℝ} {u v w : ℂ} {A B : ℝ}
    (a : 1 ≤ A) (b : 1 ≤ B) (d : 0 ≤ D u)
    (f : D u / A ≤ D v ∧ D v ≤ A * D u ∧ dist v u ≤ A * D u)
    (g : D v / B ≤ D w ∧ D w ≤ B * D v ∧ dist w v ≤ B * D v) :
    D u / (B*A + A) ≤ D w ∧ D w ≤ (B*A + A) * D u ∧
      dist w u ≤ (B*A + A) * D u := by
  have p := zero_lt_one.trans_le a
  have q := zero_lt_one.trans_le b
  have up := mul_le_mul_of_nonneg_left f.2.1 q.le
  rw [← mul_assoc] at up
  refine ⟨?_, (g.2.1.trans up).trans ?_, (dist_triangle w v u).trans ?_⟩
  · calc
      _ ≤ D u / (A*B) := div_le_div_of_nonneg_left d (mul_pos p q)
        (by rw [mul_comm A B]; exact le_add_of_nonneg_right p.le)
      _ = D u / A / B := by rw [div_div]
      _ ≤ D w := (div_le_div_of_nonneg_right f.1 q.le).trans g.1
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right p.le) d
  · rw [add_mul]
    exact add_le_add (g.2.2.trans up) f.2.2

/-- Compare the original and alternate inverse branches over the foot of
the stem at every depth, using a common constant for all lifts. -/
public theorem route {γ σ : ℝ → ℂ} {δ : ℝ}
    (cont : ContinuousOn γ I) (circle : ContinuousOn σ I) (pos : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a c : ℂ} {r : ℝ} {m : ℕ} {x y z : ℝ → ℂ}, 0 < r →
      (∀ t ∈ I, ∀ i < m, critical i c ∉ chart a r '' ball (γ t) δ) →
      (∀ t ∈ I, ∀ i < m, critical i c ∉ chart a r '' ball (σ t) δ) →
      Along c m a r γ x → Along c m a r σ y → Along c m a r γ z →
      y 0 = x 1 → z 1 = y 1 → ∀ l ≤ m,
        let u := point c (x 0) (m-l)
        let v := point c (z 0) (m-l)
        speed c l r u / C ≤ speed c l r v ∧ speed c l r v ≤ C * speed c l r u ∧
          dist v u ≤ C * speed c l r u := by
  let rev (t : ℝ) := 1-t
  have rev_cont : ContinuousOn rev I := (continuous_const.sub continuous_id).continuousOn
  have rev_maps : MapsTo rev I I := fun _ ht ↦ Icc.mem_iff_one_sub_mem.mp ht
  obtain ⟨A,hA,first⟩ := motion cont pos
  obtain ⟨B,hB,second⟩ := motion circle pos
  obtain ⟨E,hE,last⟩ := motion (cont.comp rev_cont rev_maps) pos
  have ab : 1 ≤ B*A + A := hA.trans (le_add_of_nonneg_left (by positivity))
  refine ⟨E*(B*A + A) + (B*A + A), ab.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  intro a c r m x y z p stem_clear circle_clear hx hy hz xy yz l hl
  have endpt : (1 : ℝ) ∈ I := right_mem_Icc.mpr zero_le_one
  have X := hx.truncate hl
  have Y := hy.truncate hl
  have Z := hz.truncate hl
  have f := first p (fun t ht i hi ↦ stem_clear t ht i (hi.trans_le hl))
    X.1 X.2 1 endpt
  have g := second p (fun t ht i hi ↦ circle_clear t ht i (hi.trans_le hl))
    Y.1 Y.2 1 endpt
  have h := last p (fun t ht i hi ↦ stem_clear _ (rev_maps ht) i (hi.trans_le hl))
    (Z.1.comp rev_cont rev_maps) (fun _ ht ↦ Z.2 _ (rev_maps ht)) 1 endpt
  rw [xy] at g
  simp only [comp_apply, rev, sub_zero, sub_self, yz] at h
  have d : 0 ≤ speed c l r (point c (x 0) (m-l)) := div_nonneg p.le (norm_nonneg _)
  exact chain ab hE d (chain hA hB d f g) h

end
end MandelbrotArea.Periods.Stationary
