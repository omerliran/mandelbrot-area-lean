module

public import MandelbrotArea.RecordSums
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

/-!
# Factorization of the contribution from intervals crossing a minimum
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

/-- Sum over pairs l ≤ i ≤ j < r, using a different sequence at each endpoint. -/
@[expose] public def triangle (U V : ℕ → ℝ) (l r : ℕ) :=
  total (fun j ↦ V j * total U l (j+1)) l r

public lemma join (h : l ≤ i) (v : i ≤ r) :
    total X l r = total X l i + total X i r := by
  rw [total,total,total,Finset.sum_Ico_eq_sub _ (h.trans v),Finset.sum_Ico_eq_sub _ h,
    Finset.sum_Ico_eq_sub _ v]
  ring

public lemma split (h : l ≤ i) (k : i < r) :
    triangle U V l r = triangle U V l i + triangle U V (i+1) r +
      total U l (i+1) * total V i r := by
  have p : i+1 ≤ r := k
  have m : total (fun j ↦ V j * total U (i+1) (j+1)) i r = triangle U V (i+1) r := by
    rw [join (Nat.le_succ i) p]
    simp [total,triangle]
  rw [triangle,join h k.le,← m]
  rw [add_assoc]
  refine congrArg (_+·) ?_
  unfold total
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j v
  have l₀ : i ≤ j := (Finset.mem_Ico.mp v).1
  dsimp only
  change V j * total U l (j+1) = V j * total U (i+1) (j+1) + total U l (i+1) * V j
  rw [join (h.trans (Nat.le_succ i)) (Nat.succ_le_succ l₀)]
  ring

@[expose] public def forward (q : ℕ) (t : ℝ) (i : ℕ) := D q i t

@[expose] public def reverse (q : ℕ) (t : ℝ) (i : ℕ) := D q i t / D q (i+1) t ^ 2

public lemma front (q i : ℕ) (t : ℝ) :
    total (forward q t) 0 (i+1) = prefixD q i t := by
  simp only [total,Finset.range_eq_Ico,forward,prefixD]

public lemma decompose (W : ℕ → ℝ) (q : ℕ) (t : ℝ) (n : ℕ) :
    total (fun i ↦ price q i t * W i) 0 n =
      triangle (forward q t) (fun i ↦ reverse q t i * W i) 0 n := by
  rw [triangle]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [front,price,reverse]
  ring

public lemma price_eq (q n : ℕ) (t : ℝ) :
    priceSum q n t = triangle (forward q t) (reverse q t) 0 n := by
  simpa only [priceSum,total,Finset.range_eq_Ico,mul_one] using decompose (fun _ ↦ 1) q t n

public lemma weighted_eq (q n : ℕ) (t : ℝ) :
    weightedSum q n t = triangle (forward q t) (fun i ↦ reverse q t i * prefixD q i t) 0 n := by
  simpa only [weightedSum,total,Finset.range_eq_Ico] using decompose (fun i ↦ prefixD q i t) q t n

public theorem mass_split (u : l < r) :
    mass q t l r = triangle (forward q t) (reverse q t) (l+1) r +
      prefixD q l t * total (reverse q t) l r := by
  rw [mass_eq u.le,price_eq,price_eq,split (Nat.zero_le l) u,front]
  ring

public theorem moment_split (u : l < r) :
    moment q t l r =
      triangle (forward q t) (fun i ↦ reverse q t i * prefixD q i t) (l+1) r +
      prefixD q l t * total (fun i ↦ reverse q t i * prefixD q i t) l r := by
  rw [moment_eq u.le,weighted_eq,weighted_eq,split (Nat.zero_le l) u,front]
  ring

end Records

end
end MandelbrotArea.Rigidity.Segment
