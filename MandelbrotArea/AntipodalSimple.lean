module

public import MandelbrotArea.CriticalPolynomial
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
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Simplicity of the sum of two critical iterates

An integral calculation at the prime two rules out a vanishing
parameter derivative of a critical relation. The two indices may
coincide, and no exactness of the indices is needed.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Transverse

open Polynomial

variable {c : ℂ} {n m : ℕ}

public lemma integral_critical_sum (h : critical n c + critical m c = 0) (u : m ≤ n) :
    IsIntegral ℤ c := by
  rcases u.lt_or_eq with l|l
  · have d : (gleason m).natDegree < (gleason n).natDegree := by
      rw [(gleason_monic m).2,(gleason_monic n).2]
      exact pow_lt_pow_right₀ (by decide) l
    exact ⟨gleason n + gleason m,(gleason_monic n).1.add_of_left
      (by rw [degree_eq_natDegree (gleason_monic m).1.ne_zero,
        degree_eq_natDegree (gleason_monic n).1.ne_zero]; exact_mod_cast d),by
        change aeval c (gleason n + gleason m) = 0
        rw [map_add,gleason_eval,gleason_eval,h]⟩
  · rw [l] at h
    exact center_integral (n := n) (neg_eq_self.mp (eq_neg_of_add_eq_zero_left h).symm)

private lemma two : IsIntegral ℤ (2:ℂ) := by
  rw [← one_add_one_eq_two]
  exact isIntegral_one.add isIntegral_one

public lemma integral_jet (a : IsIntegral ℤ c) (i : ℕ) :
    ∃ b u : ℂ, IsIntegral ℤ b ∧ IsIntegral ℤ u ∧ critical i c = b^2+c ∧
      deriv (critical i) c = 1+2*b*(1+2*u) := by
  induction i with
  | zero => exact ⟨0,0,isIntegral_zero,isIntegral_zero,by simp [critical],by simp [critical]⟩
  | succ i ih =>
    obtain ⟨b,u,s,t,k,l⟩ := ih
    refine ⟨critical i c,b*(1+2*u),by rw [k]; exact (s.pow _).add a,
      s.mul (isIntegral_one.add (two.mul t)),rfl,?_⟩
    rw [param_succ,l]
    ring

public lemma no_halves (z : ℂ) (i : IsIntegral ℤ z) (e : 2*z = 1) : False := by
  have q : ((1/2:ℚ) : ℂ) = z := by push_cast; linear_combination -e/2
  have k : IsIntegral ℤ ((1/2:ℚ):ℂ) := q.symm ▸ i
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_ratCast_iff.mp k)
  have t : (2:ℚ)*w=1 := by rw [show (w:ℚ) = 1/2 by simpa using hw]; norm_num
  have : 2*w=1 := by exact_mod_cast t
  omega

public theorem antipodal_simple (h : critical n c + critical m c = 0) (u : m ≤ n) :
    deriv (critical n) c + deriv (critical m) c ≠ 0 := by
  intro e
  have a := integral_critical_sum h u
  obtain ⟨x,v,p,b,f,k⟩ := integral_jet a n
  obtain ⟨y,w,s,d,g,l⟩ := integral_jet a m
  rw [f,g] at h
  rw [k,l] at e
  let t := x*v+y*w
  have i : IsIntegral ℤ t := (p.mul b).add (s.mul d)
  have z : x+y= -1-2*t := by dsimp [t]; linear_combination e/2
  have r := congrArg (fun x : ℂ ↦ x^2) z
  exact no_halves (x*y-c-2*t-2*t^2)
    ((((p.mul s).sub a).sub (two.mul i)).sub (two.mul (i.pow _))) (by
      linear_combination r-h)

public theorem Post.at_one (h : Post c n m) : relation c n m 1 ≠ 0 := by
  rw [relation_one]
  exact antipodal_simple (by rw [h.link,neg_add_cancel]) h.order

end Transverse

end
end MandelbrotArea.Periods.Renorm
