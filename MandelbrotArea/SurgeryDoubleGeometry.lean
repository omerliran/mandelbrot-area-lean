module

public import MandelbrotArea.SurgeryDoubleContract
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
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
# Transport of the separated pair to the new nearest point
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Double

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Rigidity
open scoped Classical
variable {G : ↑components} {b₀ : ℂ}

open Capture

open Shield

variable {T α : ℝ}


public lemma Step.absorb (s : Step A T α) :
    3*Real.exp (T/4)*A^2 ≤ Real.exp T := by
  have p := s.pos
  have b : 3*A^2 ≤ (T/4)^3 := by
    rw [s.old]
    linarith only [mul_le_mul_of_nonneg_right s.large (sq_nonneg T),pow_pos p 3]
  have k := b.trans (pow_le_pow_left₀ (by positivity)
    (show T/4 ≤ Real.exp (T/4) by linarith only [Real.add_one_le_exp (T/4)]) 3)
  have h := mul_le_mul_of_nonneg_left k (Real.exp_pos (T/4)).le
  rw [← pow_succ',← Real.exp_nat_mul,show ((3+1:ℕ):ℝ)*(T/4) = T by push_cast; ring] at h
  linarith only [h]

public lemma arc_size (p y : ℂ) (l : z ∈ ball (0:ℂ) (T/4)) :
    dist (arc p y z) y ≤ Real.exp (T/4)*dist y p ∧
      dist y p ≤ Real.exp (T/4)*dist (arc p y z) y := by
  have u := (Complex.abs_re_le_norm z).trans (mem_ball_zero_iff.mp l).le
  have a := abs_le.mp u
  rw [arc,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_exp,← dist_eq_norm,dist_comm p y]
  constructor
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr a.2) dist_nonneg
  rw [mul_left_comm,← Real.exp_add]
  exact le_mul_of_one_le_right dist_nonneg (Real.one_le_exp (by linarith only [a.1]))

public lemma farther (x y v : ℂ) :
    ∃ z : ℂ, (z = y ∨ z = v) ∧ dist v y ≤ 2*dist z x ∧ dist z x ≤ dist v y + dist y x := by
  rcases le_total (dist y x) (dist v x) with h|h
  · exact ⟨v,Or.inr rfl,by linarith only [h,dist_triangle_right v y x],dist_triangle _ _ _⟩
  exact ⟨y,Or.inl rfl,by linarith only [h,dist_triangle_right v y x],
    le_add_of_nonneg_left dist_nonneg⟩

public theorem repoint (s : Step A T α) (l : z ∈ ball (0:ℂ) (T/4))
    (h : dist x p ≤ dist y p) (k : dist y p ≤ A^2*dist x p) :
    ∃ v : ℂ, (v = y ∨ v = arc p y z) ∧
      dist x p ≤ Real.exp T * dist v x ∧ dist v x ≤ Real.exp T * dist x p := by
  obtain ⟨v,f,b,e⟩ := farther x y (arc p y z)
  obtain ⟨d,j⟩ := arc_size p y l
  have a := Real.exp_pos (T/4)
  have M := mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=2) s.one) a.le
  have q : 2*Real.exp (T/4) ≤ Real.exp T := by linarith only [M,a,s.absorb]
  refine ⟨v,f,?_,?_⟩
  · linarith only [h,j,mul_le_mul_of_nonneg_left b a.le,
      mul_le_mul_of_nonneg_right q (dist_nonneg (x:=v) (y:=x))]
  have u := le_mul_of_one_le_left (dist_nonneg (x:=y) (y:=p))
    (Real.one_le_exp (show 0 ≤ T/4 by linarith only [s.pos]))
  linarith only [dist_triangle_right y x p,e,h,d,u,
    mul_le_mul_of_nonneg_left k a.le,
    mul_le_mul_of_nonneg_right s.absorb (dist_nonneg (x:=x) (y:=p))]

end Double

end
end MandelbrotArea.Periods.Surgery
