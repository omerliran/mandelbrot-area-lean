module

public import MandelbrotArea.DiametricImage
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sharper derivative comparison on real orbits
-/
open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section

namespace Diametric

open Real Doubling RealBounds Expansion
variable {x y t b a c d u v s r R L U A B : ℝ} {z w D : ℂ} {n q i j m : ℕ} {f g : ℂ → ℂ}

public theorem radius (a : (c:ℂ) ∉ test n) (p : 0 < r) (u : r < R)
    (e : (realMap c)^[n] x = y) (l : ∀ j < n, Q c (j+1) ∉ Ioo (y-R) (y+R)) :
    r*R ≤ (R+r)*(dist (x:ℂ) y+r)*‖mulAt c x n‖ := by
  have k := p.trans u
  obtain ⟨g,m,h,b,w⟩ := window k e l
  have j : InjOn g (ball (y:ℂ) R) :=
    fun x i y l a ↦ (b _ i).symm.trans ((congrArg _ a).trans (b _ l))
  have zero : (y:ℂ) ∈ ball (y:ℂ) R := mem_ball_self k
  have d := (state c (g y) n).2.comp (y:ℂ) (h _ zero).differentiableAt.hasDerivAt
  have s : (quad (c:ℂ))^[n] ∘ g =ᶠ[𝓝 (y:ℂ)] id := mem_of_superset (ball_mem_nhds _ k) b
  have o := d.unique ((hasDerivAt_id (y:ℂ)).congr_of_eventuallyEq s)
  rw [m] at o
  have t : mulAt c x n ≠ 0 := left_ne_zero_of_mul (o.trans_ne one_ne_zero)
  have M := norm_pos_iff.mpr t
  let L := r*R/((R+r)*‖mulAt c x n‖)
  have yb (z : ℂ) (hz : z ∈ sphere (y:ℂ) r) : L ≤ dist (g z) (g y) := by
    have v := mem_sphere.mp hz
    have i := mem_ball.mpr (v.trans_lt u)
    have ny : g z ≠ (x:ℂ) := by
      intro q
      have f := j i zero (q.trans m.symm)
      exact p.ne (by rwa [f,dist_self] at v)
    have f := norm_growth p k (mul_ne_zero t (sub_ne_zero.mpr ny))
      (by rwa [← dist_eq_norm]) (w z i)
    rw [m,dist_eq_norm]
    unfold L
    rw [div_le_iff₀ (by positivity)]
    rw [norm_mul] at f
    linarith only [f]
  have sub := image p u h j yb
  rw [m] at sub
  by_contra! q
  have t : dist (x:ℂ) y + r < L := by
    unfold L
    rw [lt_div_iff₀ (by positivity)]
    linarith only [q]
  obtain ⟨A,i,v⟩ := exists_between (show r < L - dist (x:ℂ) y by linarith)
  apply a (disk_attracts (z:=(y:ℂ)) p i ?_)
  intro z e
  have yz : z ∈ ball (x:ℂ) L := mem_ball.mpr (by
    linarith only [mem_ball.mp e,v,dist_triangle_right z (x:ℂ) (y:ℂ)])
  obtain ⟨w,d,rfl⟩ := sub yz
  rwa [b w (closedBall_subset_ball u d)]

public theorem segment (s : NoShort c n) (h : i < n)
    (p : 0 < r) (u : r < R)
    (l : ∀ j < n-i, R ≤ dist (critical j c) (critical n c)) :
    r*R*‖dyn c i‖ ≤
      (R+r)*(dist (critical i c) (critical n c) + r) * ‖dyn c n‖ := by
  have e : (realMap c)^[n-i] (Q c (i+1)) = Q c (n+1) := by
    apply Complex.ofReal_injective
    rw [real_iterate,← crit_Q,← crit_Q,critical_eq,← iterate_add_apply,
      Nat.sub_add_cancel h.le,← critical_eq]
  have m (j) (q : j < n-i) : Q c (j+1) ∉ Ioo (Q c (n+1)-R) (Q c (n+1)+R) := by
    have v := l j q
    rw [crit_Q,crit_Q,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] at v
    intro k
    exact v.not_gt (abs_lt.mpr (by constructor <;> linarith [k.1,k.2]))
  have y := radius (s _ (Nat.sub_le _ _)) p u e m
  rw [chain_rule h.le,norm_mul,crit_Q,crit_Q,← mul_assoc]
  exact mul_le_mul_of_nonneg_right y (norm_nonneg _)

end Diametric

end
end MandelbrotArea.Periods.Renorm.Visits
