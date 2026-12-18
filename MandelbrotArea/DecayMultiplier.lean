module

public import MandelbrotArea.GeometricDecay
public import MandelbrotArea.CenterInradius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Decay gives a uniform multiplier bound

A stride m with return errors bounded by 4/2^j at times jm
excludes multipliers larger than b if 2 b^m > 1.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnRatio
noncomputable section

open ReturnJet
variable {a c z : ℂ} {n k : ℕ} {r : ℝ}

open CenterCount

public lemma threshold (m : ℕ) : ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 1 < 2*b^m := by
  have t : Tendsto (fun b : ℝ ↦ 2*b^m) (𝓝[<] 1) (𝓝 (2*1^m)) :=
    ((continuous_const.mul (continuous_id.pow m)).continuousAt).continuousWithinAt
  obtain ⟨b,h,g,y⟩ := ((t.eventually (lt_mem_nhds (by norm_num : (1:ℝ) < 2*1^m))).and
    ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (by norm_num : (0:ℝ) < 1))).and
       self_mem_nhdsWithin)).exists
  exact ⟨b,g,y,h⟩

public theorem decay_mult {p : ℂ} (h : Phase c p n) {b : ℝ} (u : 0 < b)
    {m : ℕ} (d : 0 < m) (v : 1 < 2*b^m)
    (g : ∀ j : ℕ, 0 < j → ‖jump n (j*m) c‖ ≤ 4/2^j) : ‖mulAt c p (n+1)‖ ≤ b := by
  by_contra! e
  have w : p ≠ 0 := by
    rintro rfl
    rw [mulAt,(orbit_from_zero _ _).2,norm_zero] at e
    exact u.not_gt e
  obtain ⟨i,l⟩ := eventually_atTop.1 ((slope_limit h).eventually (le_mem_nhds e))
  have y := norm_pos_iff.mpr (jump_ne h w i)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4*b^i / ‖jump n i c‖) v
  let j := k+i+1
  have q := hk.trans_le (pow_le_pow_right₀ v.le (show k ≤ j by unfold j; omega))
  rw [div_lt_iff₀ y,mul_pow,← pow_mul,Nat.mul_comm m] at q
  have t : i ≤ j*m := by unfold j; nlinarith
  have a := growth u l (j*m-i)
  rw [Nat.add_sub_of_le t] at a
  have a₁ := (le_div_iff₀ (by positivity)).mp (a.trans (g j (by unfold j; omega)))
  have a₂ := mul_le_mul_of_nonneg_left a₁ (show 0 ≤ b^i by positivity)
  rw [← mul_assoc,← mul_assoc,← pow_add,Nat.add_sub_of_le t] at a₂
  linarith

public theorem calibrated (b : ↑centers) (h : z ∈ decay (jump (index b))) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ B < 1 ∧ ∀ w ∈ ball (0:ℂ) 1,
      (inverseBranch b).g w ∈ ball z r → ‖w‖ ≤ B := by
  obtain ⟨r,p,m,u,f⟩ := h
  obtain ⟨B,l,o,d⟩ := threshold m
  refine ⟨r,B,p,l,o,fun w t v ↦ ?_⟩
  obtain ⟨a,e⟩ := (inverseBranch b).multiplier t
  obtain ⟨p,y,x,g⟩ := critical_phase a
  have a₁ := decay_mult (n:=index b) (p:=p) ⟨NeutralCycle.layer_graph b t,y,x⟩
    l u d (fun j hj ↦ f j hj _ v)
  rwa [g,mulAt,e] at a₁

end
end MandelbrotArea.Periods.ReturnRatio
