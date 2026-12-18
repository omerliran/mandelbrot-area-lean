module

public import MandelbrotArea.FoldCharts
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
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Each small pullback fits into two disks

Both centers map to the same prescribed target. Their pseudohyperbolic
neighborhoods have radius one sixteenth, so Koebe gives a uniform
comparison to the distance from any omitted point.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public lemma from_target (p : 0 < r) (h : x ∈ ball y (r/4096)) :
    ∃ w ∈ disk, ‖w‖ < 1/4096 ∧ x = y + (r:ℂ)*w := by
  have a : ‖(x-y)/(r:ℂ)‖ < 1/4096 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_iff₀ p,← dist_eq_norm]
    linarith [mem_ball.mp h]
  exact ⟨_,mem_ball_zero_iff.mpr (a.trans (by norm_num)),a,
    by rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel]⟩

public lemma to_target (p : 0 < r) (h : y+(r:ℂ)*x ∈ ball y (r/4096)) :
    ‖x‖ < 1/4096 := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg p.le] at h
  exact lt_of_mul_lt_mul_left (by linarith : r * ‖x‖ < r*(1/4096)) p.le

@[expose] public def cap (u : ℂ) := mobius u '' closedBall (0:ℂ) (1/16)

public lemma cap_sub (a : u ∈ disk) : cap u ⊆ disk :=
  image_subset_iff.mpr ((mapsTo_mobius (mem_ball_zero_iff.mp a)).mono_left
    (closedBall_subset_ball (by norm_num)))

public lemma cap_mem (a : u ∈ disk) (p : z ∈ disk) (b : ‖mobius u z‖ ≤ 1/16) : z ∈ cap u :=
  ⟨_,mem_closedBall_zero_iff.mpr b,mobius_mobius (mem_ball_zero_iff.mp a) (mem_ball_zero_iff.mp p)⟩

public lemma in_cap (a : u ∈ disk) (p : z ∈ cap u) : ‖mobius u z‖ ≤ 1/16 := by
  obtain ⟨x,b,rfl⟩ := p
  have y := mem_closedBall_zero_iff.mp b
  rwa [mobius_mobius (mem_ball_zero_iff.mp a) (by linarith : ‖x‖ < 1)]

public lemma cap_compact (a : u ∈ disk) : IsCompact (cap u) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn (fun z h ↦ ?_)
  exact (contDiffAt_mobius (n:=⊤) (mem_ball_zero_iff.mp a)
    (by linarith [mem_closedBall_zero_iff.mp h] : ‖z‖ < 1)).continuousAt.continuousWithinAt

namespace Cover

variable (s : Cover c y n r g)
include s

public lemma target (a : u ∈ disk) : (quad c)^[n] (g u) ∈ ball y r := by
  have t (z) (h : z ∈ disk) : y+(r:ℂ)*z ∈ ball y r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg s.pos.le]
    exact mul_lt_of_lt_one_right s.pos (mem_ball_zero_iff.mp h)
  rcases s.form with h|⟨_,b,p,d⟩
  · rw [h.solves _ a]; exact t _ a
  rw [d _ a]
  exact t _ (mapsTo_mobius (mem_ball_zero_iff.mp p) (disk_square a))

public theorem roots (m : x ∈ ball y (r/4096)) :
    ∃ u ∈ disk, ∃ v ∈ disk, (quad c)^[n] (g u) = x ∧ (quad c)^[n] (g v) = x ∧
      ∀ z ∈ disk, (quad c)^[n] (g z) ∈ ball y (r/4096) → z ∈ cap u ∪ cap v := by
  obtain ⟨w,p,t,rfl⟩ := from_target s.pos m
  rcases s.form with h|⟨_,b,a,e⟩
  · refine ⟨w,p,w,p,h.solves _ p,h.solves _ p,fun z d l ↦ .inl (cap_mem p d ?_)⟩
    rw [h.solves _ d] at l
    exact (tiny t (to_target s.pos l)).le.trans (by norm_num)
  have q := mem_ball_zero_iff.mp a
  obtain ⟨u,k⟩ := IsAlgClosed.exists_pow_nat_eq (mobius b w) (by decide : 0 < 2)
  have j : u ∈ disk := disk_unsquare (by rw [k]; exact mapsTo_mobius q p)
  have f (z) (d : z ∈ disk) (h : z^2 = mobius b w) :
      (quad c)^[n] (g z) = y + (r:ℂ)*w := by
    rw [e _ d,h,mobius_mobius q (mem_ball_zero_iff.mp p)]
  have o := Charts.neg_mem j
  refine ⟨u,j,-u,o,f u j k,f _ o (neg_sq u |>.trans k),fun z d l ↦ ?_⟩
  rw [e _ d] at l
  have h := mobius_move a p (mapsTo_mobius q (disk_square d))
  rw [mobius_mobius q (mem_ball_zero_iff.mp (disk_square d)),← k] at h
  exact (two_roots (h.trans_lt (tiny t (to_target s.pos l)))).imp
    (fun h ↦ cap_mem j d h.le) (fun h ↦ cap_mem o d h.le)

public theorem small (m : x ∈ ball y (r/4096)) (p : IsPreconnected S)
    (l : MapsTo ((quad c)^[n]) S (ball y (r/4096))) (b : (S ∩ (g '' disk)).Nonempty) :
    ∃ u ∈ disk, ∃ v ∈ disk, (quad c)^[n] (g u) = x ∧ (quad c)^[n] (g v) = x ∧
      S ⊆ g '' (cap u ∪ cap v) := by
  obtain ⟨u,a,v,d,e,h,t⟩ := s.roots m
  have sub : cap u ∪ cap v ⊆ disk := union_subset (cap_sub a) (cap_sub d)
  have k := ((cap_compact a).union (cap_compact d)).image_of_continuousOn
    (s.ana.continuousOn.mono sub)
  have j := DiskMap.of_bij s.ana ⟨mapsTo_image _ _,s.inj,surjOn_image _ _⟩
  refine ⟨_,a,_,d,e,h,fun z hz ↦ ?_⟩
  by_contra r
  obtain ⟨_,w,⟨q,m,rfl⟩,f⟩ := p _ _ (j.openImage _ isOpen_ball Subset.rfl)
    k.isClosed.isOpen_compl (fun _ _ ↦ or_iff_not_imp_left.mpr fun j h ↦ j (image_mono sub h))
    b ⟨z,hz,r⟩
  exact f ⟨q,t _ m (l w),rfl⟩

end Cover

end
end MandelbrotArea.Periods.Renorm.Recurrence
