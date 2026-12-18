module

public import MandelbrotArea.RadicalCatalan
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
# Computing the Taylor coefficients with signed integers
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {b u s r : ℝ} {j n m : ℕ} {σ : ℕ → ℝ}

@[expose] public def catalan (d : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => d n + ∑ k : Fin n, catalan d (k.val+1) * catalan d (n-k.val)
termination_by n => n
decreasing_by all_goals omega

@[expose] public def gaps (ε : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun n ↦ if n=0 then 1 else 0
  | i+1 => fun n ↦ (if n=0 then 1-ε i else 0)+2*ε i*catalan (gaps ε i) n

@[expose] public def convolution (d p : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | n+1 => p (n+1)+4*∑ k ∈ Finset.range (n+1), d k * convolution d p (n-k)
termination_by n => n
decreasing_by omega

@[expose] public def entries (ε : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => fun n ↦ if n=0 then 1 else 0
  | i+1 => convolution (gaps ε i) (entries ε i)

@[expose] public def realSigns (ε : ℕ → ℤ) (i : ℕ) : ℝ := ε i

@[expose] public def letters (a : ℝ) (q i : ℕ) := if 0 < Q a (q-(i+1)) then (1:ℤ) else -1

public lemma signs_letters (a : ℝ) (q : ℕ) : realSigns (letters a q) = word a q := by
  ext i
  simp only [realSigns,letters,word]
  split <;> simp

variable {ε : ℕ → ℤ}

public lemma catalan_jet (h : ∀ n, (gaps ε i n:ℝ) = jet (delta (realSigns ε) i) n) (n : ℕ) :
    (catalan (gaps ε i) n:ℝ) = jet (half (realSigns ε) i) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [catalan,Int.cast_zero,half_zero]
    | succ n =>
      rw [catalan,half_succ,Finset.sum_range,Int.cast_add,h,Int.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Int.cast_mul,ih (k.val+1) (by omega),ih (n-k.val) (by omega)]

public lemma gaps_jet (ε : ℕ → ℤ) (i n : ℕ) :
    (gaps ε i n:ℝ) = jet (delta (realSigns ε) i) n := by
  induction i generalizing n with
  | zero =>
    rw [show delta (realSigns ε) 0 = fun _ ↦ 1 by ext; simp [delta,scaled],jet_const]
    simp [gaps]
  | succ i ih =>
    rw [gaps,delta_succ,Int.cast_add,Int.cast_mul,catalan_jet ih]
    simp [realSigns]

public lemma entries_jet (ε : ℕ → ℤ) (i n : ℕ) :
    (entries ε i n:ℝ) = jet (invProd (realSigns ε) i) n := by
  induction i generalizing n with
  | zero =>
    have e : invProd (realSigns ε) 0 = fun _ ↦ 1 := by ext; simp [invProd,product]
    rw [e,jet_const]
    simp [entries]
  | succ i hi =>
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => simp [jet_zero,invProd,product_zero,entries,convolution]
      | succ n =>
        rw [entries,convolution,inv_succ,Int.cast_add,hi,Int.cast_mul,Int.cast_sum]
        simp only [Int.cast_ofNat]
        congr 2
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Int.cast_mul,gaps_jet,← entries,ih (n-k) (by omega)]

public theorem orbit_jet (a : ℝ) (q n : ℕ) :
    (entries (letters a q) q n:ℝ) = jet (invProd (word a q) q) n := by
  rw [entries_jet,signs_letters]

end Radical

end
end MandelbrotArea.Rigidity.Segment
