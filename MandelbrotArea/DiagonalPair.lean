module

public import MandelbrotArea.ShellIndex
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Pairing with analytic coordinate functions
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g h : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

@[expose] public def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n + n + 1

public lemma triangle_cast (n : ℕ) : (triangle n:ℝ) = tri n := by
  induction n with
  | zero => simp [triangle,tri]
  | succ n ih => rw [triangle]; push_cast; rw [ih]; unfold tri; ring

@[expose] public def pair (p : ℕ × ℕ) := triangle (p.1+p.2)+p.1

public lemma pair_onto : Surjective pair := by
  intro n
  induction n with
  | zero => exact ⟨(0,0),rfl⟩
  | succ n ih =>
    obtain ⟨⟨x,y⟩,rfl⟩ := ih
    cases y with
    | zero => exact ⟨(0,x+1),by simp [pair,triangle]⟩
    | succ y =>
      refine ⟨(x+1,y),?_⟩
      simp only [pair,show x+1+y = x+(y+1) by omega]; omega

public lemma pair_cast (p : ℕ × ℕ) :
    (pair p:ℝ) = tri (p.1+p.2) + p.1 := by
  unfold pair
  push_cast
  rw [triangle_cast,Nat.cast_add]

public lemma shell_pair (p : ℕ × ℕ) : shell (pair p) = (p.1:ℝ)+p.2 := by
  obtain ⟨m,a⟩ := ramp_spec (pair p)
  conv_rhs at a => rw [pair_cast]
  unfold tri at a
  have v := Nat.cast_nonneg (α:=ℝ) p.1
  have u := Nat.cast_nonneg (α:=ℝ) p.2
  rw [← Nat.cast_add]
  apply strip_eq _ _ (ramp_zero _)
  · rw [Nat.cast_add]
    by_contra! h
    have b := mul_le_mul h (add_le_add_left h 1) (by linarith : 0 ≤ ramp (pair p)+1)
      (by linarith)
    linarith
  rw [Nat.cast_add]
  by_contra! h
  have b := mul_le_mul h (add_le_add_left h 1) (by linarith) m.le
  linarith

public lemma fst_pair (p : ℕ × ℕ) : fstN (pair p) = p.1 := by
  rw [fstN,shell_pair,pair_cast]
  ring

public lemma snd_pair (p : ℕ × ℕ) : sndN (pair p) = p.2 := by
  rw [sndN,fst_pair,shell_pair]
  ring

public theorem pair_inj : Injective pair := by
  intro a b h
  apply Prod.ext
  · exact Nat.cast_injective (R:=ℝ) (by rw [← fst_pair a,h,fst_pair])
  exact Nat.cast_injective (R:=ℝ) (by rw [← snd_pair a,h,snd_pair])

@[expose] public def cantor : ℕ × ℕ ≃ ℕ := Equiv.ofBijective pair ⟨pair_inj,pair_onto⟩

end
end MandelbrotArea.AnalyticSum
