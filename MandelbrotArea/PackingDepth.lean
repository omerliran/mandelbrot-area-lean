module

public import MandelbrotArea.PackingExponent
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
# Summing the costs of the points separated at a given depth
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

variable {F : ℕ → ℂ → ℂ} {P : ℕ → ℂ} {W : ℕ → ℝ}
variable {L : ℕ → Index} {A : Index}
variable {α B : ℝ}

public lemma sparse_sum (h : Patch I F P W c R) (d : Split I F c R L) (A : Index)
    (l : 0 ≤ α) {S : ℝ}
    (e : ∑ i ∈ fine F P R (group I L A), (W i)^α ≤ S) :
    ∑ i ∈ group I L A, (W i)^α ≤ (2*R)^α + S := by
  let J := (group I L A).filter fun i ↦ ¬ gap F P i ≤ 2*(R/64)
  have v : J ⊆ I := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have b := J.sum_le_card_nsmul (fun i ↦ W i ^ α) ((2*R)^α)
    (fun _ t ↦ Real.rpow_le_rpow (h.nn _ (v t)) (h.weight (v t)) l)
  rw [nsmul_eq_mul] at b
  have u : (J.card:ℝ) ≤ 1 := by exact_mod_cast h.sparse d A
  have p := h.pos
  have g := b.trans (mul_le_of_le_one_left (by positivity) u)
  unfold fine at e
  unfold J at g
  rw [← Finset.sum_filter_add_sum_filter_not (group I L A) (fun i ↦ gap F P i ≤ 2*(R/64))]
  rw [add_comm ((2*R)^α)]
  exact add_le_add e g

public lemma before_scale (q : ∀ i ∈ I, 2*R < (64:ℝ)^(n+1) * gap F P i)
    (L : ℕ → Index) (A : Index) :
    ∀ i ∈ fine F P R (group I L A), 2*(R/64) < (64:ℝ)^n * gap F P i := by
  intro i m
  have e := q _ (Finset.mem_filter.mp (Finset.mem_filter.mp m).1).1
  rw [pow_succ] at e
  linarith

public lemma unscale (l : 0 < a) (v : ∀ i ∈ I, 0 ≤ W i)
    (h : ∑ i ∈ I, (W i / a)^α ≤ B) :
    ∑ i ∈ I, (W i)^α ≤ a^α * B := by
  have e (i) (t : i ∈ I) : (W i/a)^α = W i^α / a^α := Real.div_rpow (v i t) l.le _
  rw [Finset.sum_congr rfl e,← Finset.sum_div] at h
  exact (div_le_iff₀' (Real.rpow_pos_of_pos l _)).mp h

public theorem Budget.depth (b : Budget a α B) (h : Patch I F P W c R)
    (q : ∀ i ∈ I, 2*R < (64:ℝ)^n * gap F P i) :
    ∑ i ∈ I, (W i)^α ≤ B * R^α := by
  have p := h.pos
  have s := b.pos
  have l : 0 ≤ α := by linarith [b.gt]
  induction n generalizing I W c R with
  | zero =>
    have u : I = ∅ := Finset.eq_empty_of_forall_notMem (by
      intro i t
      have e := q i t
      rw [pow_zero,one_mul] at e
      exact e.not_ge (h.short i t))
    rw [u,Finset.sum_empty]
    positivity
  | succ n ih =>
    obtain ⟨L,d⟩ := h.divide
    obtain ⟨A,w⟩ := h.save d b.rate
    have all (j : Index) : ∑ i ∈ group I L j, W i^α ≤
        (2*R)^α + B*(R/64)^α := by
      apply sparse_sum h d j l
      exact ih (h.next d j) (before_scale q L j) (by positivity)
    have g : ∑ i ∈ group I L A, W i^α ≤ (2*R)^α + a^α * (B*(R/64)^α) := by
      apply sparse_sum h d A l
      exact unscale b.rate.pos (h.next d A).nn (ih w (before_scale q L A) (by positivity))
    have v := sum_children L (fun i ↦ W i^α) A all g
    linarith only [v,b.balance p]

public theorem Budget.packing (b : Budget a α B) (h : Patch I F P W c R) :
    ∑ i ∈ I, (W i)^α ≤ B * R^α := by
  have t : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, 2*R < (64:ℝ)^n * gap F P i := by
    apply (eventually_all_finset I).mpr
    intro i m
    have q := h.gap_pos m
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 64)).eventually
      (eventually_gt_atTop (2*R / gap F P i))] with n e
    exact (div_lt_iff₀ q).mp e
  obtain ⟨n,e⟩ := t.exists
  exact b.depth h e

end Packing

end
end MandelbrotArea.Univalent
