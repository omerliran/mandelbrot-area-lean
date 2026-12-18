module

public import MandelbrotArea.CarvedDescent
public import MandelbrotArea.LandingCases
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
# The full inverse disk at the first pullback of a given width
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

@[expose] public def linear (R : ℝ) (u : ℂ) := (R:ℂ)*u

public lemma norm_linear (p : 0 < R) (u : ℂ) : ‖linear R u‖ = R*‖u‖ := by
  rw [linear,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]

public lemma maps (p : 0 < R) : MapsTo (linear R) disk (ball 0 R) := by
  intro x h
  rw [mem_ball_zero_iff,norm_linear p]
  exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp h)

public lemma initial (c : ℂ) (p : 0 < R) :
    Chart c R 0 (linear R) (linear R) ∧ ball 0 R ⊆ linear R '' disk := by
  have b := Complex.ofReal_ne_zero.mpr p.ne'
  have d : Univalent.Sheet (linear R) :=
    ⟨fun _ _ ↦ analyticAt_const.mul analyticAt_id,fun _ _ _ _ e ↦ mul_left_cancel₀ b e⟩
  refine ⟨⟨d,by simp [linear],(maps p).mono_right
    (ball_subset_ball (by linarith)),d,fun _ _ ↦ rfl⟩,?_⟩
  intro x h
  refine ⟨x/(R:ℂ),mem_ball_zero_iff.mpr ?_,mul_div_cancel₀ _ b⟩
  rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p,
    ← mem_ball_zero_iff]

public lemma spread (a : Contraction.First c R τ n S) (b : τ ≤ 1/8) (l : i ≤ n) :
    ∃ y ∈ trace c S n i, τ*R^2 < dist y c := by
  rcases l.eq_or_lt with rfl|l
  · obtain ⟨y,p,d⟩ := a.wide.2.2.2
    exact ⟨y,⟨y,p,by simp⟩,d⟩
  by_contra! t
  apply a.earlier (n-(i+1)) (by omega) S
  refine ⟨a.wide.1,a.wide.2.1,?_,a.wide.2.2.2⟩
  intro z p
  have v := t _ (steps l (mem_image_of_mem ((quad c)^[n-(i+1)]) p))
  rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow] at v
  rw [mem_ball_zero_iff]
  exact lt_of_pow_lt_pow_left₀ 2 a.pos.le
    (by linarith only [v,mul_le_mul_of_nonneg_right b (sq_nonneg R),sq_pos_of_pos a.pos])

public theorem full (a : Contraction.First c R τ n S) (b : τ ≤ 1/8) (l : i ≤ n) :
    ∃ g, Chart c R i (linear R) g ∧ trace c S n i ⊆ g '' disk := by
  induction i with
  | zero =>
    refine ⟨linear R,(initial c a.pos).1,?_⟩
    rw [trace,Nat.sub_zero]
    exact a.wide.2.2.1.image_subset.trans (initial c a.pos).2
  | succ i ih =>
    obtain ⟨g,h,d⟩ := ih (by omega)
    refine h.lift ?_ (Carve.connected a _) ((steps l).mono_right d)
    intro u
    obtain ⟨y,v,r⟩ := spread a b (show i ≤ n by omega)
    apply a.earlier i l (g '' disk)
    refine ⟨(convex_ball (0:ℂ) 1).isPreconnected.image _ h.source.ana.continuousOn,
      u,?_,y,d v,r⟩
    rintro _ ⟨z,m,rfl⟩
    rw [h.solves _ m]
    exact maps a.pos m

public theorem through (a : Contraction.First c R τ n S) (b : τ ≤ 1/8) :
    ∃ g, Chart c R n (linear R) g ∧ S ⊆ g '' disk ∧
      ∃ v ∈ disk, g v = c ∧ critical n c = linear R v := by
  obtain ⟨g,h,d⟩ := full a b le_rfl
  simp only [trace,Nat.sub_self,iterate_zero,image_id] at d
  obtain ⟨v,p,k⟩ := d a.wide.2.1
  exact ⟨g,h,d,v,p,k,h.critical_value p k⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
