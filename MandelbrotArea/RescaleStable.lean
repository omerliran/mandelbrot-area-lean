module

public import MandelbrotArea.RescaleSquare
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Near a closest terminal pair the logarithmic speeds stay controlled
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

namespace Spacing
variable {M : ℝ} (h : Spacing c n w (M^2) d)
include h

public lemma stable (u : 1 ≤ M) (e : 32*bound^2*T ≤ M)
    (l : i < n) (p : x ∈ ball w (T*d)) :
    d*speed c i x ≤ d*speed c i w + 1/4 := by
  let F := fun y ↦ (d:ℂ)*(deriv ((quad c)^[i]) y / (quad c)^[i] y)
  have j (z : ℂ) : ‖F z‖ = d*speed c i z := by
    unfold F speed
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos]
  have o := h.pos
  have s : ball w (M^2*d) ⊆ ball w (4*(M^2*d)) :=
    ball_subset_ball (by linarith only [mul_nonneg (sq_nonneg M) o.le])
  have a : AnalyticOnNhd ℂ F (ball w (M^2*d)) := by
    intro z v
    have r := iterate_entire c i z (mem_univ z)
    exact analyticAt_const.mul (r.deriv.div r (h.free i l _ (s v)))
  have z : ∀ y ∈ ball w (M^2*d), F y ≠ 0 := by
    intro y k
    have b : deriv ((quad c)^[i]) y ≠ 0 := by
      rw [(state c y i).2.deriv]
      exact unramified (fun j m ↦ h.free j (m.trans l) _ (s k))
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr o.ne')
      (div_ne_zero b (h.free i l _ (s k)))
  rw [← j,← j]
  exact root_close h.pos bound_one u e a z (fun y m ↦ by rw [j];exact h.growth l m)
    (by rw [j];exact h.local_bound l) p

public theorem maximum (u : 1 ≤ M) (e : 32*bound^2*T ≤ M) (k : 2 ≤ T)
    (y0 : (quad c)^[n] y = 0) (v : dist y w = d) :
    ∃ J : ℝ, 0 < J ∧ 1 < 4*d*J ∧
      (∀ i < n, speed c i w ≤ J) ∧ (∃ i < n, speed c i w = J) ∧
      ∀ i < n, ∀ z ∈ ball w (T*d), speed c i z ≤ 2*J := by
  have o := h.pos
  have b : y ≠ w := dist_pos.mp (by rwa [v])
  have l : 0 < n := by
    by_contra! j
    have t := h.root
    rw [Nat.eq_zero_of_le_zero j,iterate_zero_apply] at y0 t
    exact b (y0.trans t.symm)
  obtain ⟨j,q,g⟩ := Finset.exists_max_image (Finset.range n) (fun i ↦ speed c i w)
    (Finset.nonempty_range_iff.mpr l.ne')
  have a : ∀ i < n, speed c i w ≤ speed c j w :=
    fun i r ↦ g i (Finset.mem_range.mpr r)
  have U : ∀ i < n, ∀ z ∈ ball w (T*d),
      d*speed c i z ≤ d*speed c j w + 1/4 :=
    fun i r z m ↦ (h.stable u e r m).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (a i r) o.le) _)
  have N : 1 < 4*d*speed c j w := by
    by_contra! f
    have Y : y ∈ ball w (2*d) := mem_ball.mpr (by rw [v]; linarith only [o])
    have s : ball w (2*d) ⊆ ball w (4*(M^2*d)) :=
      ball_subset_ball (by linarith only [o,mul_le_mul_of_nonneg_right h.large o.le])
    have t : ball w (2*d) ⊆ ball w (T*d) :=
      ball_subset_ball (mul_le_mul_of_nonneg_right k o.le)
    have I := inject_slow (by positivity : 0 < 2*d)
      (a:=w) (c:=c) (n:=n) (fun i r z k ↦ h.free i r z (s k))
      (fun i r z k ↦ by linarith only [f,U i r z (t k)])
    exact b (I Y (mem_ball_self (by positivity)) (y0.trans h.root.symm))
  exact ⟨_,pos_of_mul_pos_right (zero_lt_one.trans N) (by positivity),N,a,
    ⟨_,Finset.mem_range.mp q,rfl⟩,fun i r z m ↦ le_of_mul_le_mul_left
      (by linarith only [N,U i r z m]) o⟩

end Spacing

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
