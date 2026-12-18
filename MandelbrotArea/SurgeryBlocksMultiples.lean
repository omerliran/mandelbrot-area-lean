module

public import MandelbrotArea.SurgeryBlocksChain
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Repeated returns from a genuinely isolated precritical point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public lemma repeat_return (s : c ∉ attracting) (x : Point c j R)
    (p : 0 < R) (q : ℕ)
    (u : ∀ z, Earlier c j z → 10^126*(41^q*R) ≤ dist z c) :
    Point c (j+q*(j+1)) (41^q*R) := by
  induction q with
  | zero => simpa only [zero_mul,add_zero,pow_zero,one_mul] using x
  | succ q ih =>
    have f : 41^q*R ≤ 41^(q+1)*R := by
      rw [pow_succ]
      linarith only [show 0 < 41^q*R by positivity]
    have d := ih (fun z h ↦ (mul_le_mul_of_nonneg_left f (by norm_num)).trans (u z h))
    obtain ⟨v,h,b⟩ := d
    obtain ⟨y,e,l⟩ := x
    let r := Real.sqrt (41^q*R)
    have a : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have t : r^2 = 41^q*R := Real.sq_sqrt (by positivity)
    have g : ∀ z, Earlier c j z → 10^126*r^2 ≤ dist z c := by
      intro z j₀
      rw [t]
      exact (mul_le_mul_of_nonneg_left f (by norm_num)).trans (u z j₀)
    obtain ⟨z,k,j₀⟩ := return_to s a e
      (l.trans (by rw [t];exact le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num))))
      (fun _ i ↦ earlier_clear s a g i) (b.trans_eq t.symm)
    refine ⟨z,?_,?_⟩
    · rw [Nat.add_mul,one_mul,← add_assoc,iterate_add_apply,k,h]
    rw [pow_succ]
    rw [t] at j₀
    linarith only [j₀]

public theorem multiples (s : c ∉ attracting) (u : Isolated c j d (10^126*41^q))
    (p : 0 < q) (k : j < m/q) : Depths c m q (41^q*d) := by
  obtain ⟨R,v,f,x,a⟩ := u
  have l : q*(j+1) ≤ m := by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le p).mp k
  let F := fun n : ℕ ↦ j+n*(j+1)
  have y : Injective F := by
    intro i i' e
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos _) (Nat.add_left_cancel e)
  refine ⟨(Finset.range q).image F,by rw [Finset.card_image_of_injective _ y,Finset.card_range],?_⟩
  intro n h
  obtain ⟨i,t,rfl⟩ := Finset.mem_image.mp h
  have b := Finset.mem_range.mp t
  have o : (i+1)*(j+1) ≤ m := (Nat.mul_le_mul_right _ b).trans l
  rw [Nat.add_mul,one_mul] at o
  refine ⟨by unfold F;omega,?_⟩
  have w := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 41) b.le
  apply Point.mono (repeat_return s x v i ?_) (mul_le_mul w f v.le (by positivity))
  intro z t
  linarith only [mul_le_mul_of_nonneg_right w v.le,a z t]

end Blocks

end
end MandelbrotArea.Periods.Surgery
