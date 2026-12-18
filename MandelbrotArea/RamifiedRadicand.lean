module

public import MandelbrotArea.RamifiedCoverage
public import MandelbrotArea.MarkedSlope
public import MandelbrotArea.RouteObstruction
import Ray.Analytic.Log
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
# Factoring a simple contact in the parameter plane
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

public lemma gap (h : Pull a R q f) (p : 0 < R) (e : f a = a)
    (k : ∀ t ∈ ball a R, f t = t → a = t) :
    ∀ t ∈ ball a R, dslope (fun x ↦ f x - x) a t ≠ 0 := by
  intro t m
  rcases eq_or_ne t a with rfl|d
  · have s := Marked.first_hit h (mem_ball_self p) e
    have v := h.crossing_at (k := 0) p e (by simpa using s.earlier)
    simp only [Nat.zero_add,critical,deriv_id,show dyn t 0 = 1 from rfl,one_mul] at v
    rw [dslope_same,((h.ana t (mem_ball_self p)).differentiableAt.hasDerivAt.fun_sub
      (hasDerivAt_id' t)).deriv]
    intro y
    apply center_simple s.hit
    rwa [sub_eq_zero.mp y,sub_self,mul_zero] at v
  rw [dslope_of_ne _ d,slope_def_field,e,sub_self,sub_zero]
  exact div_ne_zero (sub_ne_zero.mpr (fun w ↦ d (k t m w).symm)) (sub_ne_zero.mpr d)

public lemma inside (m : d ≠ 0) (r : 64*‖d‖ ≤ R) (v : u ∈ ball (0:ℂ) 8) :
    param a d u ∈ ball a R := by
  rw [mem_ball,param_dist]
  apply lt_of_lt_of_le _ r
  rw [mul_comm (64:ℝ)]
  apply mul_lt_mul_of_pos_left _ (norm_pos_iff.mpr m)
  nlinarith only [mem_ball_zero_iff.mp v,norm_nonneg u]

public lemma square_root (h : AnalyticOnNhd ℂ f (ball 0 8))
    (e : ∀ u ∈ ball (0:ℂ) 8, f u ≠ 0) (k : f 1 = z^2) :
    ∃ g, AnalyticOnNhd ℂ g (ball 0 8) ∧ g 1 = z ∧
      ∀ u ∈ ball (0:ℂ) 8, f u = g u ^ 2 := by
  obtain ⟨g,y,_,w⟩ := h.exists_root e (by decide : (2:ℕ) ≠ 0)
  have b := k.symm.trans (w 1 (by norm_num))
  rcases eq_or_eq_neg_of_sq_eq_sq z (g 1) b with s|s
  · exact ⟨g,y,s.symm,w⟩
  · exact ⟨-g,y.neg,s.symm,by simpa only [Pi.neg_apply,neg_sq] using w⟩

public theorem root_at (h : Pull a R q f) (e : f a = a)
    (k : ∀ t ∈ ball a R, f t = t → a = t)
    (m : d ≠ 0) (r : 64*‖d‖ ≤ R) (w : f (a+d) = quad (a+d) z) :
    ∃ g, AnalyticOnNhd ℂ g (ball 0 8) ∧ g 1 = z ∧ g 0 = 0 ∧
      ∀ u ∈ ball (0:ℂ) 8, f (param a d u) = quad (param a d u) (g u) := by
  have p := norm_pos_iff.mpr m
  let y := fun u ↦ d * dslope (fun x ↦ f x - x) a (param a d u)
  have s : AnalyticOnNhd ℂ y (ball 0 8) := fun _ v ↦ analyticAt_const.mul
    (((h.ana _ (inside m r v)).sub analyticAt_id).dslope.comp (param_ana _ _ _))
  have o (u : ℂ) (v : u ∈ ball (0:ℂ) 8) : y u ≠ 0 :=
    mul_ne_zero m (gap h (by linarith only [p,r]) e k _ (inside m r v))
  have j (u : ℂ) : u^2*y u = f (param a d u) - param a d u := by
    have l := sub_smul_dslope (fun x ↦ f x - x) a (param a d u)
    rw [smul_eq_mul,e,sub_self,sub_zero,show param a d u - a = d*u^2 by simp [param]] at l
    unfold y
    rwa [← mul_assoc,mul_comm (u^2)]
  have i : y 1 = z^2 := by
    have l := j 1
    rwa [one_pow,one_mul,param_one,w,quad,add_sub_cancel_right] at l
  obtain ⟨g,b,t,v⟩ := square_root s o i
  refine ⟨fun u ↦ u*g u,fun _ q ↦ analyticAt_id.mul (b _ q),by simp [t],by simp,?_⟩
  intro u z
  rw [quad,mul_pow,← v u z,j,sub_add_cancel]

end
end MandelbrotArea.Periods.Ramified
