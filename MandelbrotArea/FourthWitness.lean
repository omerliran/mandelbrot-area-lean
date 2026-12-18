module

public import MandelbrotArea.FourthGap
public import MandelbrotArea.DoublingGap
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
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Nearby periods from the Wronskian bound

The only larger periods needed are divisors of 2p, 3p and 4p.
They lie between 4p/3 and 4p.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

@[expose] public def Later (p q : ℕ) :=
  p < q ∧ ∃ k ≤ 2, q ∣ p*(k+2)

public theorem Later.range (s : 0 < p) (h : Later p q) : 4*p ≤ 3*q ∧ q ≤ 4*p := by
  obtain ⟨l,k,v,i,b⟩ := h
  have j : 0 < i := by
    by_contra! t
    rw [show i = 0 by omega,mul_zero] at b
    exact (Nat.mul_pos s (Nat.succ_pos (k+1))).ne b.symm
  have w : i < k+2 := by
    by_contra! t
    have d := Nat.mul_lt_mul_of_pos_right l (Nat.succ_pos (k+1))
    exact d.not_ge ((Nat.mul_le_mul_left q t).trans b.ge)
  have l' := Nat.mul_le_mul_left q (show i ≤ k+1 by omega)
  have y := Nat.mul_le_mul_left q j
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> omega

@[expose] public def Apart (H : ↑components) (R : ℝ) :=
  ∀ G : ↑components, period G < period H ∨ Later (period H) (period G) →
    R ≤ dist (central G).val (central H).val

public theorem Apart.bound (h : Apart H R) (p : 0 < R) : R*jac H ≤ fourCost := by
  let a := (central H).val
  let n := period H-1
  have m : n+1 = period H := Nat.sub_add_cancel (period_pos H)
  have v : Schottky.clear a R n := by
    intro x t i l b
    obtain ⟨G,rfl,d⟩ := LocalSize.hit b
    have y := Nat.le_of_dvd (Nat.succ_pos i) d
    exact (mem_ball.mp t).not_ge (h G (Or.inl (by omega)))
  have t : NoNew a R n := by
    intro x w i l y
    let k := (n+1)*(i+2)
    have d : 0 < k := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    obtain ⟨G,rfl,f⟩ := LocalSize.hit (show critical (k-1) x = 0 by
      rw [← zero_start,Nat.sub_add_cancel d]; exact y)
    rw [Nat.sub_add_cancel d] at f
    rcases lt_trichotomy (period G) (period H) with z|z|z
    · exact False.elim ((mem_ball.mp w).not_ge (h G (Or.inl z)))
    · rw [show n = period G-1 by omega]
      exact (central_hit G).hit
    exact False.elim ((mem_ball.mp w).not_ge
      (h G (Or.inr ⟨z,i,l,by rw [← m]; exact f⟩)))
  exact fourth_gap p v (central_hit H).hit t

public theorem witness (H : ↑components) :
    ∃ G : ↑components, (period G < period H ∨ Later (period H) (period G)) ∧
      dist (central G).val (central H).val * jac H < fourCost+1 := by
  have v := jac_pos H
  have k := fourCost_pos
  by_contra! y
  have a : Apart H ((fourCost+1)/jac H) :=
    fun G h ↦ (div_le_iff₀ v).mpr (y G h)
  have t := a.bound (by positivity)
  rw [div_mul_cancel₀ _ v.ne'] at t
  linarith

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
