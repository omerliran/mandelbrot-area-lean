module

public import MandelbrotArea.LocalDimension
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Repeated small conformal-radius scores

Using the two imaginary directions gives scores below five.
The corresponding countable intersection of open sets simultaneously
contains positive-dimensional primitive families in all boundary disks.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open Imaginary
open scoped ENNReal

@[expose] public def oftenSmall := {c : ℂ |
  ∀ N : ℕ, ∃ U : ↑components, N ≤ period U ∧ score c U < 5}

public theorem small_gδ : IsGδ oftenSmall := by
  have e : oftenSmall = ⋂ n : ℕ, ⋃ U : ↑components, ⋃ _ : n ≤ period U, {c | score c U < 5} :=
    Set.ext fun _ ↦ by simp [oftenSmall]
  rw [e]
  refine .iInter fun n ↦ IsOpen.isGδ (isOpen_iUnion fun U ↦ isOpen_iUnion fun _ ↦ ?_)
  exact isOpen_lt (((continuous_id.dist continuous_const).mul continuous_const).pow 2)
    continuous_const

public theorem small_coverage {c : ℂ} (h : c ∈ oftenSmall) : Ample c := by
  have t : ∃ᶠ i in atTop, ∃ U : ↑components, period U = i ∧ score c U < 5 := by
    refine frequently_atTop.mpr fun k ↦ ?_
    obtain ⟨U,m,l⟩ := h k
    exact ⟨_,m,U,rfl,l⟩
  obtain ⟨q,j,o⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp t)
  choose U w s using o
  have u : Injective U :=
    fun i k e ↦ j.injective ((w i).symm.trans ((congrArg period e).trans (w k)))
  exact ample_of_scores U u (by norm_num : (0:ℝ) < 5) fun i ↦
    (s i).le.trans (le_mul_of_one_le_right (by norm_num) (by simp))

public lemma Tree.near_axis (V : GoodWindow) (v : ℕ → Fin 32) (n : ℕ) :
    score (image V v) (node V (encode v) n).property.component < 5 := by
  let Y := node V (encode v) n
  let a := encode v n
  obtain ⟨s,e,_,k,_,_⟩ := a.coord Y (inside V (encode v) (n+1))
  have t : ‖a.target‖ = 1 := (Imaginary.pole (decide (16 ≤ (v n).val))).unit
  have y := k (by simp [a,encode,digit])
  have l : ‖s‖ ≤ 51/50 := by linarith [norm_sub_norm_le s a.target]
  change score (choose V (encode v)) Y.property.component < 5
  rw [e,score,jac,Y.property.period_eq,Y.property.central_eq]
  change (dist (Y.val.param s) Y.val.a * ‖centerDerivative Y.val.a (Y.val.q-1)‖)^2 < 5
  rw [dist_eq_norm,Window.param,add_sub_cancel_left,norm_mul,mul_comm _ ‖s‖,mul_assoc,
    mul_comm ‖Y.val.t‖]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (mul_le_mul l Y.property.multiplier_bound (by positivity) (by norm_num)) 2)
  norm_num

public theorem Tree.small (V : GoodWindow) (v : ℕ → Fin 32) : image V v ∈ oftenSmall := by
  intro N
  have j : StrictMono (fun n ↦ (node V (encode v) n).val.q) := by
    obtain ⟨U,x,t⟩ := (relative V (encode v)).uniform
    intro i k p
    exact (t i).1.symm.trans_lt ((x p).trans_eq (t k).1)
  obtain ⟨n,t⟩ := (j.tendsto_atTop.eventually (eventually_ge_atTop N)).exists
  exact ⟨_,t.trans_eq (node V (encode v) n).property.period_eq.symm,near_axis V v n⟩

public theorem strong_dimension {c : ℂ} {r : ℝ} (a : c ∈ frontier M) (p : 0 < r) (N : ℕ) :
    (1:ℝ≥0∞)/57 ≤ dimH (ball c r ∩ (certified N ∩ oftenSmall)) := by
  obtain ⟨W,i,g,k⟩ := windows a p N
  refine (Tree.dimension ⟨W,g⟩).trans (dimH_mono ?_)
  rintro _ ⟨v,rfl⟩
  have z := Tree.certified_inside ⟨W,g⟩ i (encode v)
  exact ⟨k z.1,z.2,Tree.small ⟨W,g⟩ v⟩

end
end MandelbrotArea.Periods.Renorm.Landing
