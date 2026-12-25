module

public import MandelbrotArea.CenterGapRecurrence
public import MandelbrotArea.CenterGapTransport
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Many critical values near a weak periodic point
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.CenterGap
noncomputable section

open MandelbrotArea.Univalent Renorm
variable {c x y z a b u v w μ : ℂ} {D L M R r t s ε δ : ℝ} {n k m p q i j : ℕ}
  {B X : Set ℂ} {f g F G : ℂ → ℂ}


/-- If an iterate is nearly the identity on a small disk at x and critical
at b, every intermediate circle about b must pass near a critical value.
The circles are chosen so that they meet the inner disk of clearance at x. -/
public theorem circle_hit (dp : 0 < δ) (ds : δ ≤ 1/8) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {c x b : ℂ} {R r : ℝ} {n : ℕ}, 0 < R →
      Expansion.misses c x R → dist x b = R → mulAt c b n = 0 →
      (∀ z ∈ ball x (R/16), dist ((quad c)^[n] z) z ≤ ε * R) →
      3 * R/4 ≤ r → r ≤ 7 * R/8 →
      ∃ i : ℕ, |dist (critical i c) b - r| < δ * R := by
  obtain ⟨ε,ep,carry⟩ := transport dp
  refine ⟨ε,ep,?_⟩
  intro c x b R r n rp away near van small low high
  have e : 0 < r := by linarith
  by_contra! far
  let S := closedBall x (R/4) ∪ sphere b r
  have conn : IsPreconnected S := by
    obtain ⟨y,f,g⟩ := exists_dist_le_le (show 0 ≤ R-r by linarith) e.le
      (show dist x b ≤ r + (R-r) by linarith)
    have m : dist y b = r := by linarith [dist_triangle x y b]
    exact (convex_closedBall x (R/4)).isPreconnected.union y
      (mem_closedBall.mpr (by rw [dist_comm]; linarith)) (mem_sphere.mpr m)
      (isPreconnected_sphere (by simp) _ _)
  have mx : x ∈ S := Or.inl (mem_closedBall_self (by positivity))
  have sub : S ⊆ closedBall x (2*R) := by
    rintro z (m | m)
    · exact mem_closedBall.mpr (by linarith only [mem_closedBall.mp m,rp])
    · exact mem_closedBall.mpr (by
        linarith only [mem_sphere.mp m,high,near,rp,dist_triangle_right z x b])
  have free (z : ℂ) (hz : z ∈ S) : Expansion.misses c z (δ*R) := by
    intro i hi
    rcases hz with m | m
    · apply away i
      apply mem_ball.mpr
      linarith only [mem_ball.mp hi,mem_closedBall.mp m,dist_triangle (critical i c) z x,
        mul_le_mul_of_nonneg_right ds rp.le,rp]
    · have q := (abs_dist_sub_le (critical i c) z b).trans_lt (mem_ball.mp hi)
      rw [mem_sphere.mp m] at q
      exact (far i).not_gt q
  have bound := carry rp conn mx sub free small
  have d : Differentiable ℂ (fun z ↦ (quad c)^[n] z - z) :=
    fun z ↦ ((state c z n).2.fun_sub (hasDerivAt_id' z)).differentiableAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le e
    (C := R/32) d.diffContOnCl (fun z hz ↦ by
      rw [← dist_eq_norm]; exact bound z (Or.inr hz))
  rw [((state c b n).2.fun_sub (hasDerivAt_id' b)).deriv] at h
  change ‖mulAt c b n - 1‖ ≤ R/32/r at h
  rw [van,zero_sub,norm_neg,norm_one,le_div_iff₀ e] at h
  linarith

/-- Separated radii force separated critical values. This uses one
circle per value and needs no limit of configurations of marked points. -/
public theorem crowded (m : ℕ) (mp : 2 ≤ m) :
    ∃ N : ℕ, ∀ {c x b : ℂ} {R : ℝ} {p : ℕ} {B : Finset ℂ},
      0 < R → Expansion.misses c x R → dist x b = R →
      (∀ i, critical i c ∈ B) → (∀ n ≥ p, mulAt c b n = 0) →
      (quad c)^[p] x = x → 1 ≤ ‖mulAt c x p‖ → ‖mulAt c x p‖ ^ N ≤ 2 →
      ∃ t : Fin m → ℂ, (∀ i, t i ∈ B) ∧ (∀ i, dist (t i) x < 2*R) ∧
        ∀ i j, i ≠ j → (1/(100*(m:ℝ)))*R ≤ dist (t i) (t j) := by
  let δ : ℝ := 1/(100*(m:ℝ))
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast mp
  have pos : 0 < (m:ℝ) := by linarith
  have dp : 0 < δ := by unfold δ; positivity
  have ds : δ ≤ 1/100 := by
    unfold δ
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨ε,ep,hit⟩ := circle_hit dp (by linarith)
  obtain ⟨N,near⟩ := near_identity ep
  refine ⟨N,?_⟩
  intro c x b R p B rp away close marks zero fix lo hi
  obtain ⟨k,kp,_,small⟩ := near rp away fix lo hi
  have v := zero (p*k) (Nat.le_mul_of_pos_right _ kp)
  let D := δ*R
  let r (i : Fin m) := 3*R/4 + 4*i.val*D
  have pd : 0 < D := mul_pos dp rp
  have w : (m:ℝ)*D = R/100 := by unfold D δ; field_simp
  have up (i : Fin m) : r i ≤ 7*R/8 := by
    have lt : (i.val:ℝ) < m := by exact_mod_cast i.isLt
    unfold r
    linarith only [mul_lt_mul_of_pos_right lt pd,w,rp]
  have chooseMark (i : Fin m) : ∃ j : ℕ, |dist (critical j c) b - r i| < D :=
    hit rp away close v small (by unfold r; exact le_add_of_nonneg_right (by positivity)) (up i)
  choose f fdist using chooseMark
  let t (i : Fin m) := critical (f i) c
  have good (i : Fin m) : -D < dist (t i) b - r i ∧ dist (t i) b - r i < D :=
    abs_lt.mp (fdist i)
  refine ⟨t,fun i ↦ marks _,?_,?_⟩
  · intro i
    have e : D ≤ 1/100*R := mul_le_mul_of_nonneg_right ds rp.le
    linarith only [e,(good i).2,up i,rp,close,dist_triangle_right (t i) x b]
  have order (i j : Fin m) (a : i < j) : D ≤ dist (t i) (t j) := by
    have l : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from a)
    have sep : 4*D ≤ r j - r i := by
      unfold r
      linarith only [mul_le_mul_of_nonneg_right l pd.le]
    linarith only [sep,(good i).2,(good j).1,pd,dist_triangle_left (t j) b (t i),
      dist_comm (t j) (t i),dist_comm b (t i)]
  intro i j ne
  rcases lt_or_gt_of_ne ne with a|a
  · exact order i j a
  · rw [dist_comm]
    exact order j i a

end
end MandelbrotArea.Periods.CenterGap
