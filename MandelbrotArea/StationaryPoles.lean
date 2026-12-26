module

public import MandelbrotArea.MarkedZero
public import MandelbrotArea.PushGain
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A uniform leading coefficient and shrinking holes at repelling marks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t u ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}

/-- Continuity of the rational differential away from its marked points. -/
public lemma continuous {u : ℕ → ℂ} (b : ℕ → ℂ)
    (avoid : ∀ i < q, x ≠ u i) : ContinuousAt (differential q u b) x := by
  unfold differential
  refine tendsto_finsetSum (Finset.range q) (f := fun i y ↦ pole (u i) (b i) y) ?_
  intro i hi
  have h : x - u i ≠ 0 := sub_ne_zero.mpr (avoid i (Finset.mem_range.mp hi))
  have v : ContinuousAt (fun y : ℂ ↦ y - u i) x := continuousAt_id.sub continuousAt_const
  have l : ContinuousAt (pole (u i) (b i)) x :=
    (continuousAt_const.div (v.pow 2) (pow_ne_zero _ h)).add (continuousAt_const.div v h)
  exact l

public lemma integrable {u : ℕ → ℂ} (b : ℕ → ℂ) (k : IsCompact K)
    (avoid : ∀ i < q, u i ∉ K) : IntegrableOn (differential q u b) K := by
  refine ContinuousOn.integrableOn_compact k fun x hx ↦ ?_
  exact (continuous (x := x) (u := u) (q := q) b (fun i l e ↦ avoid i l (e ▸ hx))).continuousWithinAt

/-- Around the final mark the leading coefficient is exactly one, so the
bound on each sufficiently small annulus is independent of the period. -/
public theorem last_pole (e : ExactMark c z (n+1)) (b : ℕ → ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : ℂ, 0 < dist x (point c z n) → dist x (point c z n) < R →
      ‖differential (n+1) (point c z) b x‖ * dist x (point c z n)^2 ≤ 2 := by
  let a := point c z n
  let f := differential n (point c z) b
  let g := fun x : ℂ ↦ f x * (x-a)^2 + (1 + b n * (x-a))
  have hf : ContinuousAt f a := continuous b fun _ h ↦ (e.distinct h (Nat.lt_succ_self n)).symm
  have hg : ContinuousAt g a := by unfold g; fun_prop
  have small : ‖g a‖ < 2 := by simp [g]
  obtain ⟨R,p,w⟩ := eventually_nhds_iff_ball.mp (hg.norm.eventually (gt_mem_nhds small))
  refine ⟨R,p,?_⟩
  intro x u v
  have ne : x - a ≠ 0 := sub_ne_zero.mpr (dist_pos.mp u)
  have eq : differential (n+1) (point c z) b x * (x-a)^2 = g x := by
    rw [differential,Finset.sum_range_succ,add_mul]
    change f x * (x-a)^2 + pole a (b n) x * (x-a)^2 = _
    unfold g pole
    field_simp
  have d : ‖g x‖ < 2 := w x (mem_ball.mpr v)
  rw [← eq,norm_mul,norm_pow,← dist_eq_norm] at d
  exact d.le

/-- At a repelling marking one can enlarge the derivative scales very
slightly at every step and still keep the final radius below the square
of the multiplier modulus. -/
public theorem scales (h : 1 < ‖mulAt c z q‖) :
    ∃ r : ℕ → ℝ, r 0 = 1 ∧ (∀ i ≤ q, 0 < r i) ∧
      (∀ i < q, 2*‖point c z i‖*r i < r (i+1)) ∧ r q < ‖mulAt c z q‖^2 := by
  let M := ‖mulAt c z q‖
  have pos := one_pos.trans h
  have big : (1:ℝ)^q < M := by rw [one_pow]; exact h
  have co : ContinuousAt (fun x : ℝ ↦ x^q) 1 := continuousAt_id.pow q
  have above : ∀ᶠ u : ℝ in 𝓝[>] 1, 1 < u := self_mem_nhdsWithin
  obtain ⟨u,up,t⟩ := (above.and (co.continuousWithinAt.eventually (gt_mem_nhds big))).exists
  have small : u^q < M := t
  have un := one_pos.trans up
  have nz (i : ℕ) (l : i ≤ q) := norm_pos_iff.mpr (earlier_nonzero (norm_pos_iff.mp pos) i l)
  refine ⟨fun i ↦ ‖mulAt c z i‖*u^i,by simp [mulAt,orbit],
    fun i hi ↦ mul_pos (nz i hi) (pow_pos un i),?_,?_⟩
  · intro i hi
    have b := nz (i+1) hi
    calc
      2*‖point c z i‖ * (‖mulAt c z i‖*u^i) = ‖mulAt c z (i+1)‖*u^i := by
        rw [mulAt_step,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,← mul_assoc (2*‖point c z i‖)]
      _ < _ := by dsimp only; rw [pow_succ,← mul_assoc]; exact lt_mul_of_one_lt_right (mul_pos b (pow_pos un i)) up
  · rw [sq]
    exact mul_lt_mul_of_pos_left small pos

end
end MandelbrotArea.Periods.Stationary
