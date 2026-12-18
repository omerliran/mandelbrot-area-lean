module

public import MandelbrotArea.FullPullBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# An inverse branch containing a wide set in its interior
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Expansion

public structure Interior (c : ℂ) (n : ℕ) (S : Set ℂ) (R r : ℝ) (g : ℂ → ℂ) : Prop where
  chart : Chart c R n (linear R) g
  pos : 0 < R
  center : c ∈ S
  lower : 0 ≤ r
  upper : r < 1
  inside : S ⊆ g '' closedBall 0 r

namespace Interior

variable (h : Interior c n S R r g)
include h

public lemma inDisk : S ⊆ g '' disk :=
  h.inside.trans (image_mono (closedBall_subset_ball h.upper))

public lemma coordinate {y : ℂ} (p : y ∈ S) :
    ∃ v ∈ disk, g v = y ∧ ‖v‖ ≤ r := by
  obtain ⟨v,d,e⟩ := h.inside p
  exact ⟨v,closedBall_subset_ball h.upper d,e,mem_closedBall_zero_iff.mp d⟩

public lemma omitted (s : InfiniteReturns c) :
    ∃ y ∉ g '' disk, dist y c < (6*R/5)^2 := by
  by_contra! k
  have b := h.pos
  refine no_short s (n+1) _ le_rfl (disk_attracts (z := 0)
    (r := R) (R := 6*R/5) (by positivity) (by linarith) ?_)
  intro z hz
  have a : dist (quad c z) c < (6*R/5)^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hz) (norm_nonneg _) (by decide)
  obtain ⟨t,m,d⟩ : quad c z ∈ g '' disk := by
    by_contra u
    exact a.not_ge (k _ u)
  rw [iterate_succ_apply,← d,h.chart.solves t m]
  exact ball_subset_closedBall (maps b m)

public lemma displacement (s : InfiniteReturns c) :
    dist (g 0) c ≤ (1+stretch r)*(6*R/5)^2 := by
  obtain ⟨y,k,b⟩ := h.omitted s
  obtain ⟨v,d,e,l⟩ := h.coordinate h.center
  have a := h.chart.source.opposite k (mem_ball_zero_iff.mp d)
  rw [e,dist_comm c] at a
  have u := a.trans (mul_le_mul_of_nonneg_right (stretch_mono (norm_nonneg _) l h.upper)
    dist_nonneg)
  have t : 0 ≤ stretch r := sq_nonneg _
  linarith only [u,b,dist_triangle (g 0) y c,mul_le_mul_of_nonneg_left b.le t]

public lemma size (s : InfiniteReturns c) (e : quad c z = g 0) {T : ℝ}
    (t : 0 ≤ T) (m : 36*(1+stretch r) ≤ 25*T^2) : ‖z‖ ≤ T*R := by
  have a := h.displacement s
  rw [dist_comm,dist_eq_norm,← (square_phase n e).1] at a
  exact le_of_sq_le_sq (by linarith only [a,mul_le_mul_of_nonneg_right m (sq_nonneg R)])
    (mul_nonneg t h.pos.le)

end Interior

public theorem interior (a : Contraction.First c R τ n S) (b : τ ≤ 1/8)
    (l : 0 ≤ r) (u : r < 1)
    (d : ∀ x ∈ S, ‖(quad c)^[n] x‖ ≤ r*R) :
    ∃ g, Interior c n S R r g := by
  obtain ⟨g,h,v,_⟩ := through a b
  refine ⟨g,h,a.pos,a.wide.2.1,l,u,?_⟩
  intro x m
  obtain ⟨w,k,rfl⟩ := v m
  have e := d _ m
  rw [h.solves w k,norm_linear a.pos,mul_comm r] at e
  exact ⟨w,mem_closedBall_zero_iff.mpr (le_of_mul_le_mul_left e a.pos),rfl⟩

namespace Interior

variable (h : Interior c n S R r g)
include h

public lemma radius (m : y ∈ S) :
    (1-r)^2 * dist y (g 0) ≤ ‖deriv g 0‖ := by
  obtain ⟨v,b,d,k⟩ := h.coordinate m
  have u := mem_ball_zero_iff.mp b
  have l := (le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr u))).mp
    (Univalent.growth h.chart.source.ana h.chart.source.inj u)
  rw [d,← dist_eq_norm,mul_comm (dist _ _)] at l
  exact ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (sub_nonneg.mpr h.upper.le) (by linarith only [k]) 2)
    dist_nonneg).trans l).trans (mul_le_of_le_one_right (norm_nonneg _) u.le)

public lemma lower_scale (a : ∃ y ∈ S, τ*R^2 ≤ dist y c) :
    (1-r)^2 * (τ*R^2) ≤ 2*‖deriv g 0‖ := by
  obtain ⟨y,p,k⟩ := a
  have e := k.trans (dist_triangle y (g 0) c)
  rw [dist_comm (g 0) c] at e
  linarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (1-r)),
    h.radius p,h.radius h.center]

public lemma weight (e : quad c z = g 0) :
    ‖mulAt c z (n+1)‖ * ‖deriv g 0‖ = 2*‖z‖*R := by
  have p := h.chart.slope Charts.center_mem
  have d : deriv (linear R) 0 = (R:ℂ) := by
    change deriv (fun y : ℂ ↦ (R:ℂ)*y) 0 = (R:ℂ)
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (R:ℂ)).deriv
  rw [d,Complex.norm_real,Real.norm_of_nonneg h.pos.le] at p
  rw [View.root_weight e,mul_assoc,p]

public lemma derivative (a : ∃ y ∈ S, τ*R^2 ≤ dist y c) (u : 0 < τ)
    (e : quad c z = g 0) (k : ‖z‖ ≤ T*R) :
    ‖mulAt c z (n+1)‖ ≤ 4*T/((1-r)^2*τ) := by
  have t := sub_pos.mpr h.upper
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos h.pos)
  linarith only [mul_le_mul_of_nonneg_left (h.lower_scale a) (norm_nonneg (mulAt c z (n+1))),
    h.weight e,mul_le_mul_of_nonneg_right k h.pos.le]

end Interior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
