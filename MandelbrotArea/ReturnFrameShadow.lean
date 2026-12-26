module

public import MandelbrotArea.ReturnFrameBasic
import MandelbrotArea.ReturnFrameOrbit
import MandelbrotArea.ReverseGrowth
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A late exit separates the last value from all earlier marks
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}

/-- A uniform disk about each chart value in a closed subdisk. -/
public lemma subdisk_margin (h : DiskMap ψ U) (u : r < 1) (s : σ ≤ ‖deriv ψ 0‖)
    (m : z ∈ ψ '' closedBall 0 r) :
    ball z ((1-r)*((1-r)*σ/8)/4) ⊆ U := by
  obtain ⟨w,m,rfl⟩ := m
  have t := mem_closedBall_zero_iff.mp m
  have d := sub_pos.mpr u
  have v : ball w (1-r) ⊆ disk := by
    intro y hy
    apply mem_ball.mpr
    apply (dist_triangle y w 0).trans_lt
    linarith only [mem_ball.mp hy,mem_closedBall.mp m]
  have g := (Univalent.reverse_growth h.analytic h.bij.injOn (t.trans_lt u)).2
  have b : (1-r)*σ/8 ≤ ‖deriv ψ w‖ := by
    have l := (mul_le_mul_of_nonneg_left s d.le).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left t 1) (norm_nonneg _))
    linarith only [l,g]
  have a := koebe_quarter' (h.analytic.mono v) (h.bij.injOn.mono v)
  apply Subset.trans (ball_subset_ball ?_) (a.trans (image_subset_iff.mpr
    (fun _ m ↦ h.bij.mapsTo (v m))))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left b d.le) (by norm_num)

/-- A single allowed jump back from the terminal mark can be reused
after any step. This avoids preselecting a cyclic list of indices. -/
private lemma shadow {Y : ℕ → ℂ} {ρ C : ℝ} {J : ℕ}
    (p : 0 < ρ) (q : 0 < C) (o : ∀ j, Y (j+1) = f (Y j))
    (step : ∀ j < n, ∀ w, dist w (Y j) < ρ →
      dist (f w) (f (Y j)) ≤ C * dist w (Y j))
    (a : i < n) (u : dist (Y n) (Y i) < ρ / (C+1)^J) :
    ∀ t ≤ J, ∃ j < n, dist (Y (n+t)) (Y j) < ρ := by
  let ε := ρ / (C+1)^J
  let E (t : ℕ) := ε * (C+1)^t
  have d : 0 < ε := by unfold ε; positivity
  have b : 1 ≤ C+1 := le_add_of_nonneg_left q.le
  have inc : Monotone E := fun _ _ h ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b h) d.le
  have zero : E 0 = ε := by simp [E]
  have bound (t : ℕ) (ht : t ≤ J) : E t ≤ ρ :=
    (inc ht).trans_eq (div_mul_cancel₀ ρ (by positivity : (C+1)^J ≠ 0))
  have follow (t : ℕ) (ht : t ≤ J) :
      ∃ j < n, dist (Y (n+t)) (Y j) < E t := by
    induction t with
    | zero =>
      rw [zero]
      exact ⟨i,a,u⟩
    | succ t ih =>
      have le := Nat.le_of_succ_le ht
      obtain ⟨j,hj,h⟩ := ih le
      have s : ∃ k < n, dist (Y (j+1)) (Y k) < ε := by
        rcases (show j+1 ≤ n from hj).eq_or_lt with e|e
        · exact ⟨i,a,by rw [e]; exact u⟩
        · exact ⟨j+1,e,by rwa [dist_self]⟩
      obtain ⟨k,hk,w⟩ := s
      have c := step j hj _ (h.trans_le (bound t le))
      have l : dist (Y (n+(t+1))) (Y (j+1)) ≤ C * E t := by
        rw [← Nat.add_assoc, o, o]
        exact c.trans (mul_le_mul_of_nonneg_left h.le q.le)
      have e : E (t+1) = C * E t + E t := by
        unfold E
        rw [pow_succ]
        ring
      refine ⟨k,hk,(dist_triangle _ (Y (j+1)) _).trans_lt ?_⟩
      rw [e]
      exact add_lt_add_of_le_of_lt l (w.trans_le (zero ▸ inc (Nat.zero_le t)))
  intro t ht
  obtain ⟨j,hj,h⟩ := follow t ht
  exact ⟨j,hj,h.trans_le (bound t ht)⟩

/-- If the continued orbit leaves the source within a bounded number
of steps, the last mark stays uniformly away from every earlier one. -/
public theorem exit_separation (b : Sizes) (J : ℕ) : ∃ δ : ℝ, 0 < δ ∧
    ∀ {m n : ℕ} {x : ℂ} {ψ φ : ℂ → ℂ}, Weak b m n x ψ φ → Exits m n J x ψ →
      ∀ i < n, δ ≤ ‖(mark m n).eval x - (mark m i).eval x‖ := by
  let ρ := (1-b.r)*((1-b.r)*b.σ/8)/4
  let C := (b.L+b.L)/ρ
  have r := sub_pos.mpr b.upper
  have l := b.pos
  have s := b.lower
  have p : 0 < ρ := by unfold ρ; positivity
  have q : 0 < C := by unfold C; positivity
  refine ⟨ρ / (C+1)^J,by positivity,?_⟩
  intro m n x ψ φ h exit i hi
  let Y := fun j ↦ (mark m j).eval x
  have tube (j : ℕ) (hj : j < n) : ball (Y j) ρ ⊆ ψ '' disk :=
    subdisk_margin h.base.source b.upper h.src (h.early _ hj)
  have step (j : ℕ) (hj : j < n) (w : ℂ) (u : dist w (Y j) < ρ) :
      dist (normalized m x w) (normalized m x (Y j)) ≤ C * dist w (Y j) := by
    have maps : MapsTo (normalized m x) (ball (Y j) ρ)
        (closedBall (normalized m x (Y j)) (b.L+b.L)) := by
      intro z hz
      apply mem_closedBall.mpr
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (add_le_add
        (h.bounded _ (h.maps (tube _ hj hz)))
        (h.bounded _ (h.maps (tube _ hj (mem_ball_self p)))))
    exact Complex.dist_le_div_mul_dist_of_mapsTo_ball
      ((normalized_analytic m x).mono (subset_univ _)).differentiableOn maps (mem_ball.mpr u)
  rw [← dist_eq_norm]
  apply le_of_not_gt
  intro close
  obtain ⟨t,ht,out⟩ := exit
  obtain ⟨j,hj,e⟩ := shadow (Y := Y) p q (mark_next h.base.ne) step hi close t ht
  exact out (tube j hj (mem_ball.mpr e))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
