module

public import MandelbrotArea.InverseRadius
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Holomorphic motions of a finite critical orbit

We treat periodic critical points and strictly preperiodic orbits with a
first antipodal pair at the same time. The proof follows the lifting
method in Levin, Shen and van Strien, arXiv:1902.06732, Sections 4 and 5.
Here all the lifts and bounds will be written directly for the polynomial
z ↦ z² + c.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

public structure Post (c : ℂ) (n m : ℕ) : Prop where
  order : m ≤ n
  early : ∀ i < n, critical i c ≠ 0
  apart : ∀ i j, i < j → j ≤ n → critical i c ≠ critical j c
  link : critical n c = -critical m c
  bounded : ∀ i ≤ n, ‖critical i c‖ ≤ 2

@[expose] public def vector (c μ : ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => 2*critical i c*μ*vector c μ i + 1

public structure Motion (c μ t : ℂ) (n m : ℕ) (R : ℝ) (f : ℕ → ℂ → ℂ) : Prop where
  pos : 0 < R
  base : ∀ i ≤ n, f i 0 = critical i c
  analytic : ∀ i ≤ n, AnalyticOnNhd ℂ (f i) (ball 0 R)
  slope : ∀ i ≤ n, deriv (f i) 0 = t*vector c μ i
  apart : ∀ i j, i < j → j ≤ n → ∀ z ∈ ball (0:ℂ) R, f i z ≠ f j z
  bound : ∀ i ≤ n, ∀ z ∈ ball (0:ℂ) R, ‖f i z‖ ≤ 4
  link : ∀ z ∈ ball (0:ℂ) R, f n z = -f m z

variable {c μ t : ℂ} {n m : ℕ} {R : ℝ} {f : ℕ → ℂ → ℂ}

public lemma Post.start (h : Post c n m) (v : vector c μ n = -vector c μ m) :
    ∃ R f, Motion c μ 1 n m R f := by
  let g (i : ℕ) (z : ℂ) := critical i c + z*vector c μ i
  have b (i : ℕ) : g i 0 = critical i c := by simp [g]
  have d (i : ℕ) : AnalyticOnNhd ℂ (g i) univ :=
    fun _ _ ↦ analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have a (i : ℕ) : ContinuousAt (g i) 0 := (d i 0 (mem_univ _)).continuousAt
  have e : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i ∈ Iic n, ‖g i z‖ < 4 ∧
      ∀ j ∈ Ioc i n, g i z - g j z ≠ 0 := by
    apply (eventually_all_finite (finite_Iic n)).mpr
    intro i hi
    apply Eventually.and
    · exact (a i).norm.eventually_lt continuousAt_const (by rw [b]; linarith [h.bounded i hi])
    · apply (eventually_all_finite (finite_Ioc i n)).mpr
      intro j hj
      exact ((a i).sub (a j)).eventually_ne (by
        rw [Pi.sub_apply,b,b]; exact sub_ne_zero.mpr (h.apart i j hj.1 hj.2))
  obtain ⟨r,p,l⟩ := Metric.eventually_nhds_iff_ball.mp e
  refine ⟨r,g,p,fun i _ ↦ b i,fun i _ z _ ↦ d i z (mem_univ _),fun i _ ↦ ?_,
    fun i j a k z hz ↦ sub_ne_zero.mp ((l z hz i (a.le.trans k)).2 j ⟨a,k⟩),
    fun i hi z hz ↦ (l z hz i hi).1.le,fun z _ ↦ ?_⟩
  · exact (((hasDerivAt_id' (0:ℂ)).mul_const (vector c μ i)).const_add (critical i c)).deriv
  · simp [g,h.link,v,add_comm]

namespace Motion

variable (h : Motion c μ t n m R f)
include h

public lemma origin : (0:ℂ) ∈ ball (0:ℂ) R := mem_ball_self h.pos

public lemma slope_bound : ‖t‖ ≤ 8/R := by
  have b := h.bound 0 (Nat.zero_le _)
  have a : MapsTo (f 0) (ball 0 R) (closedBall (f 0 0) 8) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [b z hz,b 0 h.origin])
  have s := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z hz ↦ (h.analytic 0 (Nat.zero_le _) z hz).differentiableAt.differentiableWithinAt) a h.pos
  rwa [h.slope 0 (Nat.zero_le _),vector,mul_one] at s

end Motion

end Transverse

end
end MandelbrotArea.Periods.Renorm
