module

public import MandelbrotArea.InverseSchedule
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
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Continuing a univalent chart over a smaller concentric disk

The quadratic root can be chosen through either of the two
preimages of a specified point. No continuation is needed past the
first encounter with the critical value.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

public lemma restrict_disk (a : Pullback c 0 n r g) (p : 0 < ρ) (l : ρ ≤ r) :
    ∃ f, Pullback c 0 n ρ f ∧ f '' disk ⊆ g '' disk ∧
      ∀ x ∈ g '' disk, ‖(quad c)^[n] x‖ < ρ → x ∈ f '' disk := by
  let b := (ρ:ℂ)/(r:ℂ)
  have j : 0 < ‖b‖ ∧ ‖b‖ ≤ 1 := by
    rw [show b = (ρ:ℂ)/(r:ℂ) from rfl,norm_div,Complex.norm_real,Complex.norm_real,
      Real.norm_of_nonneg p.le,Real.norm_of_nonneg a.pos.le]
    exact ⟨div_pos p a.pos,(div_le_one a.pos).mpr l⟩
  have k (z) (h : z ∈ disk) : b*z ∈ disk := by
    rw [disk,mem_ball_zero_iff,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) j.2).trans_lt (mem_ball_zero_iff.mp h)
  have o : (r:ℂ)*b = ρ := mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr a.pos.ne')
  refine ⟨fun z ↦ g (b*z),⟨p,fun z h ↦ (a.ana _ (k z h)).comp
    (analyticAt_const.mul analyticAt_id),fun z h ↦ ?_⟩,?_,?_⟩
  · rw [a.solves _ (k z h),← mul_assoc,o]
  · rintro _ ⟨z,m,rfl⟩
    exact ⟨_,k z m,rfl⟩
  rintro _ ⟨z,m,rfl⟩ t
  rw [center_eq a m] at t
  refine ⟨z/b,mem_ball_zero_iff.mpr ?_,by dsimp only; rw [mul_div_cancel₀ _ (norm_pos_iff.mp j.1)]⟩
  rw [norm_div,div_lt_one j.1,show b = (ρ:ℂ)/(r:ℂ) from rfl,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg p.le,Real.norm_of_nonneg a.pos.le,lt_div_iff₀ a.pos,mul_comm]
  exact t

public lemma next (p : Pullback c 0 n r g) (v : c ∉ g '' disk) (a : quad c x ∈ g '' disk) :
    ∃ f, Pullback c 0 (n+1) r f ∧ x ∈ f '' disk := by
  obtain ⟨u,t,k⟩ := a
  have h : AnalyticOnNhd ℂ (fun z ↦ g z-c) disk :=
    fun z m ↦ (p.ana _ m).sub analyticAt_const
  obtain ⟨f,l,_,e⟩ := h.exists_root (fun w d b ↦ v ⟨w,d,sub_eq_zero.mp b⟩) (n:=2) (by decide)
  have s (w) (d : w ∈ disk) : quad c (f w) = g w := by rw [quad,← e _ d,sub_add_cancel]
  have build {H : ℂ → ℂ} (o : AnalyticOnNhd ℂ H disk)
      (a : ∀ z ∈ disk, quad c (H z) = g z) : Pullback c 0 (n+1) r H :=
    ⟨p.pos,o,fun z m ↦ by rw [iterate_succ_apply,a _ m,p.solves _ m]⟩
  have y : (f u)^2 = x^2 := add_right_cancel ((s _ t).trans k)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp y with rfl|q
  · exact ⟨f,build l s,_,t,rfl⟩
  exact ⟨fun z ↦ -f z,build (fun z m ↦ (l z m).neg)
    (fun z m ↦ by rw [quad,neg_sq]; exact s _ m),_,t,by simp [q]⟩

public lemma start (p : 0 < r) (m : x ∈ ball 0 r) :
    ∃ g, Pullback c 0 0 r g ∧ x ∈ g '' disk := by
  refine ⟨fun z ↦ r*z,⟨p,fun _ _ ↦ analyticAt_const.mul analyticAt_id,fun _ _ ↦ by simp⟩,
    x/r,mem_ball_zero_iff.mpr ?_,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne')⟩
  rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg p.le,div_lt_one p,← mem_ball_zero_iff]

end
end MandelbrotArea.Periods.Renorm.Contraction
