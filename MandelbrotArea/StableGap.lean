module

public import MandelbrotArea.RealBarrier
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Real gaps in a bounded-orbit continuum are stable

Separate a missing point of the real interval by a bounded open set
whose boundary lies in the given continuum and its reflection. The
maximum principle applied to every iterate gives a uniform bound.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


open Doubling
open scoped ComplexConjugate

namespace Barrier

variable {K : Set ℂ} {a b x c : ℝ} {w z : ℂ}

private lemma positive (h : 2*‖z‖ < ‖w‖) : 0 < (pair w z).re := by
  have q := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply] at q
  rw [pair,Complex.mul_re,Complex.sub_re,Complex.sub_re,Complex.sub_im,Complex.sub_im,
    Complex.conj_re,Complex.conj_im]
  linarith [sq_nonneg (2*z.re-w.re),sq_nonneg z.re,sq_nonneg z.im,sq_nonneg w.im]

public lemma bounded (k : IsCompact K) (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K) :
    Bornology.IsBounded (region K a b) := by
  obtain ⟨R,r⟩ := k.isBounded.exists_norm_le
  refine isBounded_closedBall.subset (show region K a b ⊆ closedBall 0 (2*R) from ?_)
  intro w hw
  rw [mem_closedBall_zero_iff]
  by_contra! q
  have h (z) (hz : z ∈ K) : 0 < (pair w z).re := positive (by linarith [r z hz])
  have m (z) (hz : z ∈ K) : 0 < (rightRoot (pair w z)).re ∧
      (rightRoot (pair w z))^2 = pair w z := by
    obtain ⟨y,hy,e⟩ := right_choice (h z hz)
    rw [← e,right_square hy]
    exact ⟨hy,rfl⟩
  apply hw.2
  refine ⟨rightRoot ∘ pair w,?_,fun z hz ↦ (m z hz).2,(m _ ha).1,(m _ hb).1⟩
  apply continuousOn_of_forall_continuousAt
  intro z hz
  exact (right_analytic (h z hz)).continuousAt.comp (by unfold pair; fun_prop)

public lemma middle (k : IsPreconnected K) (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K)
    (l : a ≤ x) (r : x ≤ b) (n : (x:ℂ) ∉ K) : (x:ℂ) ∈ region K a b := by
  have s : ∀ z ∈ K, z - (x:ℂ) ≠ 0 := fun z hz ↦ sub_ne_zero.mpr (by rintro rfl; contradiction)
  refine ⟨fun z hz ↦ by rw [pair,Complex.conj_ofReal]; exact mul_ne_zero (s z hz) (s z hz),?_⟩
  rintro ⟨g,c,e,u,v⟩
  let H := fun z : ℂ ↦ (g z * conj (z-(x:ℂ))).re
  have m : ContinuousOn H K := Complex.continuous_re.comp_continuousOn
    (c.mul (by fun_prop : ContinuousOn (fun z : ℂ ↦ conj (z-(x:ℂ))) K))
  have y (t : ℝ) : H t = (g t).re*(t-x) := by
    simp [H,Complex.mul_re]
  have p := k.intermediate_value ha hb m (show (0:ℝ) ∈ Icc (H a) (H b) by
    rw [y,y]
    exact ⟨mul_nonpos_of_nonneg_of_nonpos u.le (sub_nonpos.mpr l),
      mul_nonneg v.le (sub_nonneg.mpr r)⟩)
  obtain ⟨z,hz,mz⟩ := p
  have a := e z hz
  rw [pair,Complex.conj_ofReal,← sq] at a
  have b := Complex.normSq_pos.mpr (s z hz)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with h|h
  · unfold H at mz
    rw [h,Complex.mul_conj,Complex.ofReal_re] at mz
    linarith
  · unfold H at mz
    rw [h,neg_mul,Complex.mul_conj,Complex.neg_re,Complex.ofReal_re] at mz
    linarith

public lemma commute (c : ℝ) (z : ℂ) (n : ℕ) :
    (quad (c:ℂ))^[n] (conj z) = conj ((quad (c:ℂ))^[n] z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate_succ_apply',quad,ih]

public theorem stable (k : IsCompact K) (i : IsPreconnected K)
    (d : ∃ B : ℝ, ∀ z ∈ K, ∀ j : ℕ, ‖(quad (c:ℂ))^[j] z‖ ≤ B)
    (ha : (a:ℂ) ∈ K) (hb : (b:ℂ) ∈ K)
    (l : a ≤ x) (r : x ≤ b) (n : (x:ℂ) ∉ K) : StablePhase (c:ℂ) x := by
  obtain ⟨B,u⟩ := d
  obtain ⟨R,p,m⟩ := Metric.mem_nhds_iff.mp ((isOpen k ha hb).mem_nhds (middle i ha hb l r n))
  refine ⟨R,B,p,fun w hw j ↦ ?_⟩
  have e : Differentiable ℂ ((quad (c:ℂ))^[j]) :=
    fun z ↦ (iterate_entire _ _ _ (mem_univ _)).differentiableAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (bounded k ha hb)
    (e.diffContOnCl) ?_ (subset_closure (m hw))
  intro y hy
  rcases edge k ha hb hy with g|g
  · exact u y g j
  · simpa only [commute,Complex.norm_conj] using u (conj y) g j

end Barrier

end
end MandelbrotArea.Periods.Renorm
