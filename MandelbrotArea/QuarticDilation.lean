module

public import MandelbrotArea.QuarticRays
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Termwise differentiation along a coordinate dilation
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.LatticeTheta.Quartic.Zeta
noncomputable section

open ArithmeticTerm PureZeta MeasureTheory Periods PolynomialGrid
variable {D n m s E v u k : ℕ} {f g : ℕ → ℕ} {a : ℝ}

namespace Euler
variable {z : Point D} {i : Fin D} {b c : Indices D → ℂ}

@[expose] public def theta (i : Fin D) (F : Point D → ℂ) (z : Point D) :=
  deriv (fun t : ℂ ↦ F (boost z i t)) 1

public lemma Good.dilation (h : Good b) (g : openDisk z) (i : Fin D) :
    HasDerivAt (fun t : ℂ ↦ series b (boost z i t)) (series (weight i b) z) 1 := by
  obtain ⟨R,k,u⟩ := enlarge g i
  let f (x : Indices D) (t : ℂ) := mon b z x * t^(x i)
  let f' (x : Indices D) (t : ℂ) := mon b z x * ((x i:ℂ)*t^(x i-1))
  have a (x) (t) (_e : t ∈ Metric.ball (0:ℂ) R) : HasDerivAt (f x) (f' x t) t := by
    simpa [f,f',mul_one] using ((hasDerivAt_id' t).pow (x i)).const_mul (mon b z x)
  have y (x) (t) (e : t ∈ Metric.ball (0:ℂ) R) :
      ‖f' x t‖ ≤ ‖mon (weight i b) (boost z i R) x‖ := by
    rw [Metric.mem_ball,dist_zero_right] at e
    dsimp only [f']
    rw [mon_boost,mon_weight,← mul_assoc,norm_mul,norm_mul _ ((R:ℂ) ^ (x i)),norm_pow,
      norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans k)]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) e.le _).trans
      (pow_le_pow_right₀ k.le (Nat.sub_le _ _))) (norm_nonneg _)
  have w : (1:ℂ) ∈ Metric.ball 0 R := by simpa using k
  have m : Summable (fun x ↦ f x 1) := by simpa [f] using h _ g
  have v := hasDerivAt_tsum_of_isPreconnected ((h.weighted i _ u).norm) Metric.isOpen_ball
    (convex_ball (0:ℂ) R).isPreconnected a y w m w
  simpa only [series,mon_boost,mon_weight,f,f',one_pow,mul_one] using v

public lemma Good.theta_eq (h : Good b) (g : openDisk z) (i : Fin D) :
    theta i (series b) z = series (weight i b) z := (h.dilation g i).deriv

public lemma theta_congr {F G : Point D → ℂ}
    (h : ∀ z, openDisk z → F z = G z) (e : openDisk z) (i : Fin D) :
    theta i F z = theta i G z := by
  apply Filter.EventuallyEq.deriv_eq
  have v : Continuous (fun t : ℂ ↦ ‖z i‖ * ‖t‖) :=
    continuous_const.mul continuous_norm
  have w : ‖z i‖ * ‖(1:ℂ)‖ < 1 := by simpa using e i
  filter_upwards [v.continuousAt.eventually (gt_mem_nhds w)] with t ht
  apply h
  intro j
  by_cases u : j=i
  · subst j
    rw [boost,ite_eq_left rfl,norm_mul]
    exact ht
  simpa [boost,u] using e j

end Euler

end
end MandelbrotArea.LatticeTheta.Quartic.Zeta
