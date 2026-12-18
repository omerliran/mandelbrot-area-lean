module

public import MandelbrotArea.RegularCycle
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reciprocal-time separation from a neutral cycle

Transport a separate real scale at each point of the orbit. Unit
multiplier modulus makes the scales periodic. The quadratic error in
these coordinates is at most the square of the displacement.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {c p z : ℂ} {q i n : ℕ}

public lemma bounded (a : c ∈ M) (u : 0 < q) (h : IsPeriodicPt (quad c) q p) :
    ‖p‖ ≤ 2 := by
  by_contra! t
  have m {x : ℂ} (k : 2 < ‖x‖) : ‖x‖ < ‖quad c x‖ := by
    have v := norm_sub_norm_le (x^2) (-c)
    rw [norm_pow,norm_neg,sub_neg_eq_add] at v
    unfold quad
    nlinarith [show ‖c‖ ≤ 2 from critical_bound a 0]
  have b (j : ℕ) : ‖p‖ < ‖(quad c)^[j+1] p‖ := by
    induction j with
    | zero => exact m t
    | succ j ih =>
      rw [iterate_succ_apply']
      exact ih.trans (m (t.trans ih))
  have l := b (q-1)
  rw [Nat.sub_add_cancel u,h.eq] at l
  exact (lt_irrefl _ l)

public lemma avoids (a : c ∈ M) (u : 0 < q) (h : IsPeriodicPt (quad c) q p)
    (i : ℕ) : ¬ Esc c (point c p i) := by
  rintro ⟨n,l⟩
  exact (le_trans l (bounded a u ((h.apply_iterate i).apply_iterate n))).not_gt (by norm_num)

public structure Orbit (c p : ℂ) (q : ℕ) : Prop where
  inside : c ∈ M
  pos : 0 < q
  periodic : (quad c)^[q] p = p
  unit : ‖mulAt c p q‖ = 1

public structure Scales (c p : ℂ) (q : ℕ) (r : ℕ → ℝ) : Prop where
  step : ∀ i < q, r (i+1) = 2*‖point c p i‖*r i
  small : ∀ i < q, r i ≤ 1 ∧ r i^2 ≤ r (i+1)
  positive : ∀ i < q, 0 < r i
  closes : r q = r 0

namespace Orbit
variable (h : Orbit c p q)
include h

public lemma norm (j : ℕ) : ‖point c p j‖ ≤ 2 :=
  bounded h.inside h.pos ((show IsPeriodicPt (quad c) q p from h.periodic).apply_iterate j)

public lemma nonzero : mulAt c p q ≠ 0 := norm_pos_iff.mp (h.unit.symm ▸ zero_lt_one)

public theorem scales : ∃ r, Scales c p q r := by
  let b := fun i ↦ ‖mulAt c p i‖
  let cap := fun i ↦ min (1/b i) (b (i+1)/b i^2)
  have t (i) (l : i ≤ q) : 0 < b i := norm_pos_iff.mpr (earlier_nonzero h.nonzero i l)
  obtain ⟨i,v,m⟩ := (Finset.range q).exists_min_image cap
    ⟨0,Finset.mem_range.mpr h.pos⟩
  have k := Finset.mem_range.mp v
  have s : 0 < cap i := lt_min (div_pos one_pos (t _ k.le))
    (div_pos (t _ k) (sq_pos_of_pos (t _ k.le)))
  refine ⟨fun j ↦ cap i*b j,fun j _ ↦ ?_,fun j l ↦ ?_,fun j l ↦ mul_pos s (t _ l.le),?_⟩
  · unfold b
    rw [mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
    ring
  · obtain ⟨g,f⟩ := le_min_iff.mp (m j (Finset.mem_range.mpr l))
    refine ⟨(le_div_iff₀ (t j l.le)).mp g,?_⟩
    have y := (le_div_iff₀ (sq_pos_of_pos (t j l.le))).mp f
    linarith [mul_le_mul_of_nonneg_left y s.le]
  · rw [show b q = 1 from h.unit,show b 0 = 1 by simp [b,mulAt,orbit]]

end Orbit

namespace Scales

variable {r : ℕ → ℝ} (s : Scales c p q r)
include s

public lemma propagate (l : i < q) (k : ℕ)
    (v : dist z (point c p i) < r i / (k+2)) :
    dist (quad c z) (point c p (i+1)) < r (i+1) / (k+1) := by
  let u := point c p i
  have m : dist (quad c z) (quad c u) ≤ 2*‖u‖*dist z u + (dist z u)^2 := by
    rw [dist_eq_norm,dist_eq_norm,show quad c z-quad c u = 2*u*(z-u)+(z-u)^2 by
      unfold quad; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  rw [point_step]
  refine m.trans_lt (lt_of_lt_of_le (add_lt_add_of_le_of_lt
    (mul_le_mul_of_nonneg_left v.le (by positivity)) (pow_lt_pow_left₀ v dist_nonneg
      (by decide : 2 ≠ 0))) ?_)
  rw [div_pow,← mul_div_assoc,← s.step _ l]
  have a := (s.small _ l).2
  have b : 0 ≤ r (i+1) := (sq_nonneg _).trans a
  refine (add_le_add_right (div_le_div_of_nonneg_right a (sq_nonneg _)) _).trans ?_
  field_simp
  linarith

public theorem separates (h : Orbit c p q) (k : ℕ) (w : 3 ≤ ‖(quad c)^[k] z‖)
    (l : i < q) : r i / (k+1) ≤ dist z (point c p i) := by
  induction k generalizing z i with
  | zero =>
    simp only [Nat.cast_zero,zero_add,div_one]
    rw [iterate_zero_apply] at w
    rw [dist_eq_norm]
    linarith [s.small i l,h.norm i,norm_sub_norm_le z (point c p i)]
  | succ k ih =>
    rw [iterate_succ_apply] at w
    by_contra! b
    rw [Nat.cast_succ,add_assoc,one_add_one_eq_two] at b
    have t := s.propagate l k b
    rcases (show i+1 ≤ q from l).eq_or_lt with e|e
    · rw [e,s.closes,show point c p q = point c p 0 from h.periodic] at t
      exact t.not_ge (ih w h.pos)
    · exact t.not_ge (ih w e)

end Scales

public theorem Orbit.distance (h : Orbit c p q) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, ∀ z, 3 ≤ ‖(quad c)^[k] z‖ →
      ∀ i < q, δ / (k+1) ≤ dist z (point c p i) := by
  obtain ⟨r,s⟩ := h.scales
  obtain ⟨j,v,l⟩ := (Finset.range q).exists_min_image r ⟨0,Finset.mem_range.mpr h.pos⟩
  have a := Finset.mem_range.mp v
  refine ⟨r j,s.positive j a,(s.small j a).1,fun k z w i t ↦ ?_⟩
  exact (div_le_div_of_nonneg_right (l _ (Finset.mem_range.mpr t))
    (by positivity)).trans (s.separates h k w t)

end NeutralCycle

end
end MandelbrotArea.Periods
