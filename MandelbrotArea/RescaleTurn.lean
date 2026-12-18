module

public import MandelbrotArea.RescaleWindow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Doubling of significant slopes by lifting a half-turn
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b M K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

public lemma flip (h : (quad c)^[j] x = (quad c)^[j] y) (v : x ≠ y) :
    ∃ i < j, (quad c)^[i] x = -(quad c)^[i] y := by
  induction j with
  | zero => exact (v h).elim
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply',quad,quad,add_left_inj,
      sq_eq_sq_iff_eq_or_eq_neg] at h
    rcases h with e|e
    · obtain ⟨i,t,a⟩ := ih e
      exact ⟨i,t.trans (Nat.lt_succ_self _),a⟩
    · exact ⟨j,Nat.lt_succ_self _,e⟩

public lemma after_flip (k : i < j) (v : (quad c)^[i] x = -(quad c)^[i] y) :
    (quad c)^[j] x = (quad c)^[j] y := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le k
  rw [Nat.add_comm,iterate_add_apply,iterate_add_apply,iterate_succ_apply',
    iterate_succ_apply',v,quad,quad,neg_sq]

namespace Window
variable (h : Window c n w v L R ε)
include h

/-- One full turn at time j has a first collision between the two
orbits. Their preceding values are negatives of each other. -/
public lemma turn (l : j < n) (e : 2*ε ≤ slope L j) (b : 8*π < R*slope L j) :
    ∃ i < j, slope L j ≤ 2 * slope L i + 3*ε := by
  obtain ⟨z,m,p⟩ := h.lift (t:=2*(π:ℂ)*Complex.I) l e (by
    rw [norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_two,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]; linarith)
  have t : ‖L j z‖ = 2*π := by
    rw [p,norm_mul,Complex.norm_I,mul_one,norm_mul,Complex.norm_two,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  have y : z ≠ 0 := by
    intro g
    rw [g,h.start _ l,norm_zero] at t
    linarith only [t,Real.pi_pos]
  have g : (quad c)^[j] (w+v*z) = (quad c)^[j] w := by
    rw [h.repr _ l _ m,p,Complex.exp_two_pi_mul_I,mul_one]
  obtain ⟨i,o,a⟩ := flip g (by simpa using mul_ne_zero h.scale y)
  refine ⟨i,o,?_⟩
  have k := o.trans l
  have u : π ≤ ‖L i z‖ := by
    by_contra! d
    apply no_opposite (y:=0) (by simpa using d : ‖L i z - 0‖ < π)
    apply mul_left_cancel₀ (h.free i k)
    rw [← h.repr _ k _ m,Complex.exp_zero,mul_neg,mul_one]
    exact a
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr y)
  linarith only [(abs_le.mp (h.proximity l m)).1,(abs_le.mp (h.proximity k m)).2,u,t]

/-- A half-turn of the i-th iterate forces every later logarithm to
have a full period there. Either the later slope is negligible or it
is at least twice the first slope up to the linearization error. -/
public lemma doubling (l : i < j) (r : j < n) (e : 2*ε ≤ slope L i)
    (b : 4*π < R*slope L i) :
    slope L j ≤ ε ∨ 2*slope L i ≤ slope L j + 3*ε := by
  have k := l.trans r
  obtain ⟨z,m,p⟩ := h.lift (t:=(π:ℂ)*Complex.I) k e (by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]; linarith)
  have t : ‖L i z‖ = π := by
    rw [p,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have y : z ≠ 0 := by
    intro g
    rw [g,h.start _ k,norm_zero] at t
    linarith only [t,Real.pi_pos]
  have a : (quad c)^[i] (w+v*z) = -(quad c)^[i] w := by
    rw [h.repr _ k _ m,p,Complex.exp_pi_mul_I,mul_neg_one]
  have u : Complex.exp (L j z) = 1 := by
    apply mul_left_cancel₀ (h.free _ r)
    rw [← h.repr _ r _ m,mul_one]
    exact after_flip l a
  by_cases d : ‖L j z‖ < 2*π
  · left
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr y)
    have p := (abs_le.mp (h.proximity r m)).1
    rw [no_period u d,norm_zero] at p
    linarith only [p]
  right
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr y)
  linarith only [le_of_not_gt d,t,(abs_le.mp (h.proximity r m)).2,
    (abs_le.mp (h.proximity k m)).1]

end Window

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
