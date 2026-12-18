module

public import MandelbrotArea.RescaleSpeed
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
# Simultaneous rescaling at a maximum logarithmic derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

public lemma weighted_peak (o : 0 < r) (l : 0 < n)
    (p : ∀ i < n, ∀ x ∈ closedBall a r, (quad c)^[i] x ≠ 0) :
    ∃ i < n, ∃ w ∈ closedBall a r, ∀ j < n, ∀ x ∈ closedBall a r,
      (r-dist x a)*speed c j x ≤ (r-dist w a)*speed c i w := by
  let F := fun i (x : ℂ) ↦ (r-dist x a)*speed c i x
  have q (i) (l : i < n) : ContinuousOn (F i) (closedBall a r) := by
    have j := (iterate_entire c i).mono (subset_univ (closedBall a r))
    exact (continuousOn_const.sub (continuous_id.dist continuous_const).continuousOn).mul
      (j.deriv.continuousOn.div j.continuousOn (fun x hx ↦ p i l x hx)).norm
  choose! z d v using fun i (l : i < n) ↦ (isCompact_closedBall a r).exists_isMaxOn
    (nonempty_closedBall.mpr o.le) (q i l)
  obtain ⟨i,e,t⟩ := Finset.exists_max_image (Finset.range n) (fun i ↦ F i (z i))
    (Finset.nonempty_range_iff.mpr l.ne')
  have m := Finset.mem_range.mp e
  exact ⟨i,m,z i,d i m,fun j k x b ↦ (v j k b).trans (t _ (Finset.mem_range.mpr k))⟩

/-- If the final iterate identifies two points on a tiny disk with
no nearby earlier zeros, re-center at a maximum for all earlier
logarithmic derivatives at once. -/
public theorem from_collision (o : 0 < r) (b : 1 ≤ B)
    (d : ∀ j < n, ∀ z ∈ ball a r, (quad c)^[j] z ≠ 0)
    (v : ¬ InjOn ((quad c)^[n]) (ball a (r/(16*B)))) :
    ∃ w ∈ ball a (r/2), ∃ J : ℝ, 0 < J ∧ 4*B ≤ (r/2-dist w a)*J ∧
      (∀ i < n, speed c i w ≤ J) ∧ (∃ i < n, speed c i w = J) ∧
      ∀ i < n, ∀ z ∈ ball w ((r/2-dist w a)/2), speed c i z ≤ 2*J := by
  have l : 0 < n := by
    by_contra! t
    rw [Nat.eq_zero_of_le_zero t,iterate_zero] at v
    exact v (injOn_id _)
  have h := zero_lt_one.trans_le b
  have m : 0 < r/(16*B) := by positivity
  have k : r/(16*B) < r/4 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith only [o,mul_le_mul_of_nonneg_left b o.le]
  have s : closedBall a (r/2) ⊆ ball a r := closedBall_subset_ball (half_lt_self o)
  have q : ball a (r/(16*B)) ⊆ closedBall a (r/2) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have u : ¬ ∀ i < n, ∀ z ∈ ball a (r/(16*B)), r/(16*B) * speed c i z ≤ 1 :=
    fun p ↦ v (inject_slow m (fun i g z e ↦ d i g z (s (q e))) p)
  push Not at u
  obtain ⟨j,t,x,e,y⟩ := u
  obtain ⟨i,p,w,_,f⟩ := weighted_peak (a:=a) (c:=c) (half_pos o) l
    (fun i z x e ↦ d i z _ (s e))
  have L : 4*B ≤ (r/2-dist w a)*speed c i w := by
    apply le_trans _ (f j t x (q e))
    rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at y
    nlinarith only [y,mul_le_mul_of_nonneg_right
      ((mem_ball.mp e).trans k).le (speed_nn c j x)]
  have D : 0 < r/2-dist w a := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) L)
    (speed_nn _ _ _)
  have t : 0 < speed c i w := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) L) D.le
  refine ⟨w,mem_ball.mpr (by linarith),speed c i w,t,L,fun j p ↦ ?_,⟨i,p,rfl⟩,?_⟩
  · exact le_of_mul_le_mul_left (f j p w (mem_closedBall.mpr (by linarith))) D
  intro j l z a'
  have u := mem_ball.mp a'
  have x := dist_triangle z w a
  apply le_of_mul_le_mul_left _ D
  linarith only [f j l z (mem_closedBall.mpr (by linarith)),
    mul_le_mul_of_nonneg_right (show r/2-dist w a ≤ 2*(r/2-dist z a) by linarith)
      (speed_nn c j z)]

public theorem window_on (o : 0 < r) (b : 1 ≤ B) (p : 0 < R) (k : R ≤ B)
    (e : 0 < ε) (l : 3*R ≤ B*ε)
    (d : ∀ j < n, ∀ z ∈ ball a r, (quad c)^[j] z ≠ 0)
    (t : ¬ InjOn ((quad c)^[n]) (ball a (r/(16*B)))) :
    ∃ w ∈ ball a (r/2), ∃ v L, Window c n w v L R ε := by
  obtain ⟨w,m,J,u,j,s,⟨i,z,q⟩,g⟩ := from_collision o b d t
  let v := ((J:ℂ)⁻¹)
  have nrm : ‖v‖ = J⁻¹ := by
    unfold v
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u]
  have y {x} (h : x ∈ ball (0:ℂ) B) : w+v*x ∈ ball w ((r/2-dist w a)/2) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,nrm,inv_mul_lt_iff₀ u]
    linarith only [j,mem_ball_zero_iff.mp h,b]
  refine ⟨w,m,v,open_window (c:=c) (n:=n) (w:=w) p k e l
    (norm_pos_iff.mp (by rw [nrm]; positivity)) ?_ ?_ ?_ ?_⟩
  · intro h i x g
    apply d h i
    rw [mem_ball]
    linarith only [o,mem_ball.mp m,dist_triangle (w+v*x) w a,mem_ball.mp (y g)]
  · intro k u' x h
    rw [nrm,inv_mul_le_iff₀ u,mul_comm J]
    exact g k u' _ (y h)
  · intro k h
    rw [nrm,inv_mul_le_iff₀ u,mul_one]
    exact s k h
  exact ⟨i,z,by rw [nrm,q,inv_mul_cancel₀ u.ne']⟩

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
