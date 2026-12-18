module

public import MandelbrotArea.ClearLifts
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Return multipliers from an invariant continuum

The continuum need only be compact, connected, invariant under
the return, and contain zero. If a disk of five times its radius
is free of earlier critical values, Koebe gives a universal bound
on the multiplier along the critical orbit.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Clear
noncomputable section


variable {c z y : ℂ} {g : ℂ → ℂ} {n q i : ℕ} {R r : ℝ} {K U V : Set ℂ}

public structure Core (c : ℂ) (n : ℕ) (R : ℝ) (K : Set ℂ) : Prop where
  pos : 0 < R
  compact : IsCompact K
  joined : IsPreconnected K
  zero : 0 ∈ K
  return_mem : MapsTo ((quad c)^[n+1]) K K
  bound : ∀ z ∈ K, ‖z‖ ≤ R
  prior : ∀ i < n, 5*R ≤ ‖critical i c‖

public theorem of_level (h : Level c (n+1) U V) (p : 0 < R)
    (b : ∀ z ∈ filled ((quad c)^[n+1]) U, ‖z‖ ≤ R)
    (a : ∀ i < n, 5*R ≤ ‖critical i c‖) :
    Core c n R (filled ((quad c)^[n+1]) U) :=
  ⟨p,h.restriction.compact,h.connected.2,h.critical,Level.advance,b,a⟩

public lemma coord (p : 0 < r) (z : ℂ) :
    r * ‖coordinate c n r z‖ = ‖(quad c)^[n+1] z - critical n c‖ := by
  rw [coordinate,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,mul_div_cancel₀ _ p.ne']

public theorem Lift.growth (l : Lift c n r g)
    (e : g (coordinate c n r z) = quad c z) (b : ‖coordinate c n r z‖ < 1) :
    ‖dyn c n‖ * ‖z‖^2 * (1-‖coordinate c n r z‖)^2 ≤ ‖(quad c)^[n+1] z-critical n c‖ := by
  have h := Univalent.growth l.ana l.injective b
  rw [e,l.mark,quad,add_sub_cancel_right,norm_pow,le_div_iff₀ (by
    exact sq_pos_of_pos (sub_pos.mpr b))] at h
  have d := congrArg norm l.slope
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg l.pos.le] at d
  rw [mul_assoc,← coord l.pos]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by rw [← mul_assoc,d])

namespace Core

variable (h : Core c n R K)
include h

public lemma final_mem : critical n c ∈ K := by
  rw [← zero_start]
  exact h.return_mem h.zero

public lemma final_bound : ‖critical n c‖ ≤ R := h.bound _ h.final_mem

public theorem lifted : ∃ g, Lift c n (4*R) g := by
  have p := h.pos
  apply lift (by positivity)
  intro i t
  exact (show 4*R ≤ ‖critical i c‖-‖critical n c‖ by
    linarith [h.prior i t,h.final_bound]).trans (norm_sub_norm_le _ _)

public lemma half (hz : z ∈ K) : ‖coordinate c n (4*R) z‖ ≤ 1/2 := by
  have p : 0 < 4*R := by have := h.pos; positivity
  apply le_of_mul_le_mul_left _ p
  rw [coord p]
  exact (norm_sub_le _ _).trans (by linarith [h.bound _ (h.return_mem hz),h.final_bound])

public theorem size : ∀ z ∈ K, ‖dyn c n‖ * ‖z‖ ≤ 8 := by
  obtain ⟨g,l⟩ := h.lifted
  obtain ⟨w,hw,m⟩ := h.compact.exists_isMaxOn ⟨0,h.zero⟩ continuous_norm.continuousOn
  have b : MapsTo (coordinate c n (4*R)) K disk := fun _ hz ↦
    mem_ball_zero_iff.mpr ((h.half hz).trans_lt (by norm_num))
  have t := l.growth (l.along h.joined h.zero b hw) (mem_ball_zero_iff.mp (b hw))
  have e := t.trans ((norm_sub_le _ _).trans
    (add_le_add (m (h.return_mem hw)) (m h.final_mem)))
  have a := (mul_le_mul_of_nonneg_left
    (show 1/4 ≤ (1-‖coordinate c n (4*R) w‖)^2 by nlinarith [h.half hw])
    (by positivity : 0 ≤ ‖dyn c n‖ * ‖w‖^2)).trans e
  intro z hz
  refine (mul_le_mul_of_nonneg_left (m hz) (norm_nonneg _)).trans ?_
  rcases (norm_nonneg w).eq_or_lt with v|v
  · simp [← v]
  · apply le_of_mul_le_mul_right _ v
    linarith

public theorem multiplier : ‖dyn c (n+1)‖ ≤ 16 := by
  rw [dyn_succ,norm_mul,norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [h.size _ h.final_mem]

end Core

end
end MandelbrotArea.Periods.Renorm.Clear
