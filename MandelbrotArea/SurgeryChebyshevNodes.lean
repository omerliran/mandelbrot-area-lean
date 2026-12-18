module

public import MandelbrotArea.SurgeryChebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# All the dyadic barrier nodes lie on the exterior ray
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Barrier

open Visits

variable {u d e K α β' : ℝ} {Q : ℝ → ℂ} {Z : List ℝ}
  {F G : ℂ → ℂ}

@[expose] public def row (Z : List ℝ) (u : ℝ) :=
  (Z.map (fun b ↦ 1-b*u)).prod

/-- All factors have their zero strictly in $(0,1)$. -/
public structure Nodes (Z : List ℝ) (n : ℕ) (t : ℝ) : Prop where
  large : ∀ b ∈ Z, 1 < b
  count : Z.length = 2^n
  weight : Z.sum = 2*((2:ℝ)^n)^2/(1-t)
  product : ∀ u, wave n u-t = (1-t)*row Z u

public theorem nodes (n : ℕ) (d : -1 < t) (e : t < 1) :
    ∃ Z, Nodes Z n t := by
  induction n generalizing t with
  | zero =>
    have q := sub_pos.mpr e
    refine ⟨[2/(1-t)],?_,by simp,by simp,?_⟩
    · simp only [List.mem_singleton,forall_eq]
      exact (one_lt_div q).mpr (by linarith)
    intro u
    simp only [wave,row,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    field_simp
    ring
  | succ n ih =>
    let s := Real.sqrt ((1+t)/2)
    have a : s^2 = (1+t)/2 := Real.sq_sqrt (by linarith)
    have p : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have l : s < 1 := by nlinarith
    obtain ⟨L,u⟩ := ih (show -1 < s by linarith) l
    obtain ⟨K,v⟩ := ih (show -1 < -s by linarith) (by linarith)
    refine ⟨L ++ K,fun _ b ↦ (List.mem_append.mp b).elim (u.large _) (v.large _),?_,?_,?_⟩
    · rw [List.length_append,u.count,v.count,pow_succ,mul_two]
    · rw [List.sum_append,u.weight,v.weight,pow_succ (2:ℝ) n]
      have j : 0 < 1-s := by linarith
      have k : 0 < 1- -s := by linarith
      have f := sub_pos.mpr e
      field_simp
      linear_combination 4 * a
    have w : 1-t = 2*(1-s)*(1- -s) := by linarith only [a]
    intro x
    rw [wave,show 2*wave n x^2-1-t = 2*((wave n x-s)*(wave n x- -s)) by
      linarith only [a],u.product,v.product,w]
    simp only [row,List.map_append,List.prod_append]
    ring

end Barrier

end
end MandelbrotArea.Periods.Surgery
