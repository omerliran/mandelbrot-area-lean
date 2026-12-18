module

public import MandelbrotArea.ReturnProfile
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
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Finite critical orbits in the attracting locus

In a source chart the return has the form z ↦ f(z²), with f
injective. The two preimages of its fixed point w have opposite
signs. Starting from zero the orbit cannot reach −w, by Schwarz-Pick.
-/

open Filter Set Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.ReturnJet
noncomputable section


open Renorm
variable {c p z w : ℂ} {n q : ℕ} {g f : ℂ → ℂ} {U V : Set ℂ}

open scoped ComplexConjugate
variable {φ ψ : ℂ → ℂ}

private lemma negative_far (l : w ∈ disk) (e : w ≠ 0) :
    ‖w‖ < ‖mobius w (-w)‖ := by
  have u := mem_ball_zero_iff.mp l
  rw [mobius_def,norm_div,lt_div_iff₀ (norm_mobius_denom_pos u (by simpa)),
    sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_two]
  have h := norm_sub_le (1:ℂ) (conj w*(-w))
  rw [norm_one,norm_mul,RCLike.norm_conj,norm_neg] at h
  rw [mul_comm (2:ℝ)]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr e)
  nlinarith [norm_nonneg w]

private lemma contract (a : AnalyticOnNhd ℂ f disk) (m : MapsTo f disk disk)
    (b : w ∈ disk) (e : f w = w) (d : z ∈ disk) :
    ‖mobius w (f z)‖ ≤ ‖mobius w z‖ := by
  have h := (a.contDiffOn isOpen_ball.uniqueDiffOn).dist_le_mul_mobius_of_mapsTo_unit_ball
    (m.mono_right ball_subset_closedBall) (mem_ball_zero_iff.mp b) (mem_ball_zero_iff.mp d)
  rw [e,mul_comm] at h
  rw [mobius_def w (f z),norm_div,div_le_iff₀ (norm_mobius_denom_pos (mem_ball_zero_iff.mp b)
    (mem_ball_zero_iff.mp (m d)))]
  exact h

public theorem Pull.no_hit (h : Pull c p n U V φ ψ w) (e : p ≠ 0) (i : ℕ) :
    ((quad c)^[n+1])^[i] 0 ≠ p := by
  obtain ⟨f,a,m,r,t⟩ := h.transition
  have v : w ≠ 0 := fun b ↦ e (h.src.symm.trans ((congrArg φ b).trans h.center))
  have b := h.inside
  have u : AnalyticOnNhd ℂ (fun z ↦ f (z^2)) disk := fun z hz ↦
    (a _ (disk_square hz)).comp (f := fun z : ℂ ↦ z^2) (analyticAt_id.pow _)
  have d : MapsTo (fun z ↦ f (z^2)) disk disk := fun _ l ↦ m (disk_square l)
  have s (k : ℕ) : ∃ z ∈ disk, ‖mobius w z‖ ≤ ‖w‖ ∧
      ((quad c)^[n+1])^[k] 0 = φ z ∧ z ≠ w := by
    induction k with
    | zero => exact ⟨0,Charts.center_mem,by simp,h.center.symm,v.symm⟩
    | succ k ih =>
      obtain ⟨z,l,y,x,g⟩ := ih
      refine ⟨f (z^2),d l,(contract u d b r l).trans y,?_,?_⟩
      · rw [iterate_succ_apply',x,h.equation _ l,t _ (disk_square l)]
      · intro j
        have p := (t _ (disk_square l)).symm.trans ((congrArg φ j).trans (h.src.trans h.dst.symm))
        have k := h.target.bij.injOn (disk_square l) (disk_square b) p
        have q := (sq_eq_sq_iff_eq_or_eq_neg.mp k).resolve_left g
        exact (negative_far b v).not_ge (q ▸ y)
  obtain ⟨z,l,_,y,g⟩ := s i
  exact fun v ↦ g (h.source.bij.injOn l b (y.symm.trans (v.trans h.src.symm)))

public theorem Phase.no_hit (h : Phase c p n) (e : p ≠ 0) (i : ℕ) :
    ((quad c)^[n+1])^[i] 0 ≠ p := by
  have u := near_one ‖mulAt c p (n+1)‖
  obtain ⟨k,hk,l⟩ := (Eventually.and (show ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k from self_mem_nhdsWithin) (u.eventually (gt_mem_nhds h.multiplier_lt))).exists
  obtain ⟨_,_,_,_,_,d,_⟩ := h.almost hk l
  exact d.no_hit e i

end
end MandelbrotArea.Periods.ReturnJet
