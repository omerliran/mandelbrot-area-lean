module

public import MandelbrotArea.FiniteProjection
import Mathlib.Analysis.Complex.Polynomial.Basic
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Omitting a prescribed set on a concentric subdisk
-/

open Set Filter Function Metric
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Univalent.Punctured
noncomputable section

open Periods.Renorm
variable {f g h F : ℂ → ℂ} {x y z w c v p q u : ℂ}
variable {s t r a b R M ε δ ρ τ : ℝ} {n m i j k : ℕ} {E : Set ℂ}

variable {U : Set ℂ}

public lemma progress (p : 0 < r) (l : r < 1) (m : ‖u^2‖ < r) :
    ‖u‖ < 1 ∧ 2*‖u‖/(1+‖u‖^2) ≤ 1-(1-r)^2/8 := by
  rw [norm_pow] at m
  have y : ‖u‖ < 1 := by nlinarith
  have h : 1-r ≤ 2*(1-‖u‖) := by nlinarith [sq_nonneg (1-‖u‖)]
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ 1-r) h 2
  refine ⟨y,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [b,mul_le_mul_of_nonneg_left m.le (sq_nonneg (1-r)),
    mul_le_mul_of_nonneg_left l.le (sq_nonneg (1-r))]

/-- Simultaneous lifting of all analytic disks based at a point, with an
arbitrarily large inner disk mapping to the specified bounded region. -/
public theorem finite_avoidance (p : 0 < r) (l : r < 1) (v : 0 < ρ)
    (k : ball c ρ ⊆ U) (o : 0 < R) (y : U ⊆ ball c R) :
    ∃ F : ℂ → ℂ, Projection c U F ∧ MapsTo F (ball 0 r) U := by
  let t := 1-(1-r)^2/8
  have a : 0 ≤ t := by unfold t; nlinarith
  have b : t < 1 := by unfold t; linarith only [sq_pos_of_pos (sub_pos.mpr l)]
  by_contra! z
  have h (n : ℕ) : ∃ F : ℂ → ℂ, Projection c U F ∧ ‖deriv F 0‖ ≤ R*t^n := by
    induction n with
    | zero =>
      refine ⟨_,initial o y,?_⟩
      rw [(((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).const_add c).deriv,
        mul_one,Complex.norm_real,Real.norm_of_nonneg o.le,pow_zero,mul_one]
    | succ i ih =>
      obtain ⟨F,d,e⟩ := ih
      obtain ⟨x,s,w⟩ : ∃ x ∈ ball (0:ℂ) r, F x ∉ U := by
        by_contra! m
        exact z F d (fun _ hx ↦ m _ hx)
      obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < (2:ℕ))
      obtain ⟨j,b⟩ := progress p l (mem_ball_zero_iff.mp s)
      obtain ⟨f,g⟩ := d.descend j w
      exact ⟨_,f,by rw [g,pow_succ t,← mul_assoc R]; exact mul_le_mul e b (by positivity) (by positivity)⟩
  obtain ⟨n,m⟩ := exists_pow_lt_of_lt_one (div_pos v o) b
  obtain ⟨F,d,e⟩ := h n
  exact ((lt_div_iff₀' o).mp m).not_ge ((d.lower v k).trans e)

end
end MandelbrotArea.Univalent.Punctured
