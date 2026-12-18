module

public import MandelbrotArea.BackwardLinear
public import MandelbrotArea.ApproachInverse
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
# A first approach to the critical point need not start near the critical value
-/

open Set Filter Metric
open Function hiding Pullback
open scoped Topology Real
namespace MandelbrotArea.Periods.Backward
noncomputable section

open Renorm Visits Expansion
open MandelbrotArea.Univalent

variable {c x z y u w v : ℂ} {f g : ℂ → ℂ} {n m j k i l q : ℕ} {R r d a b s : ℝ}

open Contraction.Carve Contraction.Carve.Clearance MandelbrotArea.Rigidity
open MandelbrotArea.Univalent.Cut

public lemma protected_point (h : Chart c R i f g) (p : 0 < R) (d : c ∉ test (i+1)) :
    ∃ y ∉ g '' disk, dist y c < (2048*R)^2 := by
  by_contra! k
  refine d (disk_attracts (z := 0) (r := 1024*R) (R := 2048*R) (by positivity)
    (by linarith) ?_)
  intro z hz
  have a : dist (quad c z) c < (2048*R)^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hz) (norm_nonneg _) (by decide)
  obtain ⟨t,m,b⟩ : quad c z ∈ g '' disk := by
    by_contra u
    exact a.not_ge (k _ u)
  rw [iterate_succ_apply,← b,h.solves t m]
  exact ball_subset_closedBall (h.bound m)

public lemma inner_stretch (p : ‖x‖ ≤ 1/64) : stretch ‖x‖ ≤ 4 :=
  (stretch_mono (norm_nonneg _) (p.trans (by norm_num : (1:ℝ)/64 ≤ 1/3))
    (by norm_num)).trans_eq stretch_third

public lemma edge_stretch (m : v ∈ disk) (p : (1/10^25)^2 < 1-‖v‖) :
    stretch ‖v‖ ≤ 10^101 := by
  have k := mem_ball_zero_iff.mp m
  have y : (1+‖v‖)/(1-‖v‖) ≤ 2*10^50 := by
    rw [div_le_iff₀ (sub_pos.mpr k)]
    linarith only [k,p]
  exact (pow_le_pow_left₀ (div_nonneg (by positivity) (sub_pos.mpr k).le) y 2).trans
    (by norm_num)

public theorem rim (h : Chart c R i f g) (p : 0 < R) (d : c ∉ test (i+1))
    (t : ‖x‖ ≤ 1/64) (k : 10^120*R^2 ≤ dist (g x) c)
    (m : v ∈ disk) (e : g v = c) : 1-‖v‖ ≤ (1/10^25)^2 := by
  by_contra! b
  obtain ⟨y,q,l⟩ := protected_point h p d
  have a := h.source.opposite q (mem_ball_zero_iff.mp m)
  rw [e,dist_comm c] at a
  have u := a.trans (mul_le_mul_of_nonneg_right (edge_stretch m b) dist_nonneg)
  have r := h.source.outside q (t.trans_lt (by norm_num))
  have s := r.trans (mul_le_mul_of_nonneg_right (inner_stretch t) dist_nonneg)
  linarith only [k,u,l,s,dist_triangle (g x) y c,sq_pos_of_pos p]

public lemma away (h : Chart c R i f g) (p : 0 < R) (t : ‖x‖ ≤ 1/64)
    (e : g x = (quad c)^[n-i] z) (l : i < n) (u : Clear c z n (10^60*R)) :
    Away c R i (g 0) := by
  intro j b
  have w : 0 ∉ images c g j '' disk := by
    rintro ⟨y,m,k⟩
    exact h.noncritical b ⟨y,m,rfl⟩ k
  have a : Sheet (images c g j) := ⟨h.string.hol _ b.le,h.string.inj _ b.le⟩
  have r := (a.outside w (t.trans_lt (by norm_num))).trans
    (mul_le_mul_of_nonneg_right (inner_stretch t) dist_nonneg)
  rw [dist_zero_right,dist_zero_right,images,comp_apply,comp_apply,e,← iterate_add_apply] at r
  linarith only [u (j+(n-i)) (by omega),r,p]

end
end MandelbrotArea.Periods.Backward
