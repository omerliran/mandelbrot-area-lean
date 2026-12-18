module

public import MandelbrotArea.PushRingArea
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.Liouville
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Products of consecutive distances at the interpolation nodes
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Rings

@[expose] public def indices (k : ℕ) := Finset.Ico 1 (k+1)
@[expose] public def fac (k : ℕ) := ∏ j ∈ indices k, (j:ℝ)

public lemma mem {i k : ℕ} : i ∈ indices k ↔ 1 ≤ i ∧ i ≤ k := by
  simp [indices]

public lemma fac_pos (k : ℕ) : 0 < fac k := by
  refine Finset.prod_pos fun i h ↦ ?_
  exact_mod_cast (show 0 < i from (mem.mp h).1)

public lemma fac_add (k i : ℕ) :
    fac i * (∏ j ∈ indices k, ((i:ℝ)+j)) = fac (k+i) := by
  have s := Finset.prod_Ico_add (fun x : ℕ ↦ (x:ℝ)) 1 (k+1) i
  push_cast at s
  unfold fac indices
  rw [s,show 1+i=i+1 by omega,show k+1+i=k+i+1 by omega]
  exact Finset.prod_Ico_consecutive _ (by omega) (by omega)

public lemma convex (l : i ≤ k) : fac k ^ 2 ≤ fac (k-i) * fac (k+i) := by
  have t : fac (k-i) * (∏ j ∈ indices i, (((k-i:ℕ):ℝ)+j)) = fac k := by
    rw [fac_add,show i+(k-i)=k by omega]
  have b : (∏ j ∈ indices i, (((k-i:ℕ):ℝ)+j)) ≤ (∏ j ∈ indices i, ((k:ℝ)+j)) := by
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
      fun _ _ ↦ add_le_add_left (by exact_mod_cast Nat.sub_le k i) _
  rw [sq,← fac_add i k |>.trans (congrArg fac (Nat.add_comm i k)),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (t.ge.trans
    (mul_le_mul_of_nonneg_left b (fac_pos _).le)) (fac_pos _).le

public lemma diff_prod (l : i ∈ indices k) :
    (i:ℝ) * (∏ j ∈ (indices k).erase i, |(i:ℝ)-j|) = fac i * fac (k-i) := by
  obtain ⟨p,v⟩ := mem.mp l
  have e : (indices k).erase i = Finset.Ico 1 i ∪ Finset.Ico (i+1) (k+1) := by
    ext j
    simp only [Finset.mem_erase,mem,Finset.mem_union,Finset.mem_Ico]
    omega
  have d : Disjoint (Finset.Ico 1 i) (Finset.Ico (i+1) (k+1)) := by
    refine Finset.disjoint_left.mpr fun j h g ↦ ?_
    simp only [Finset.mem_Ico] at h g
    omega
  have a : (∏ j ∈ Finset.Ico 1 i, |(i:ℝ)-j|) = ∏ j ∈ Finset.Ico 1 i, (j:ℝ) := by
    have t := Finset.prod_Ico_reflect (fun j : ℕ ↦ (j:ℝ)) 1 (n:=i) (m:=i) (by omega)
    rw [show i+1-i=1 by omega,show i+1-1=i by omega] at t
    refine Eq.trans (Finset.prod_congr rfl ?_) t
    intro j h
    have m := (Finset.mem_Ico.mp h).2.le
    rw [Nat.cast_sub m,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast m))]
  have b : (∏ j ∈ Finset.Ico (i+1) (k+1), |(i:ℝ)-j|) = fac (k-i) := by
    have t := Finset.prod_Ico_add (fun j : ℕ ↦ |(i:ℝ)-j|) 1 (k-i+1) i
    rw [show 1+i=i+1 by omega,show k-i+1+i=k+1 by omega] at t
    rw [← t]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_add,sub_add_cancel_left,abs_neg,abs_of_nonneg (by positivity)]
  rw [e,Finset.prod_union d,a,b,← mul_assoc]
  congr 1
  rw [fac,indices,Finset.prod_Ico_succ_top p,mul_comm]

end Rings

end
end MandelbrotArea.Periods.Pushforward
