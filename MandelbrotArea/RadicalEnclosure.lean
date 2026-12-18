module

public import MandelbrotArea.RadicalSquare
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
# An integer certificate for an individual coefficient comparison
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Radical
variable {j n m : ℕ}

public structure Enclosure (ε : ℕ → ℤ) (q : ℕ) (u v D : ℤ) (lo hi : ℕ → ℤ) : Prop where
  unit : 0 < D
  pos : 0 < u
  le : 4*u ≤ v
  start : lo 0 = 0 ∧ hi 0 = 0
  inside : ∀ i < q, 0 < numerator D u v (lo i)
  step : ∀ i, i+1 < q → ∃ l h : ℤ,
    l^2*v ≤ numerator D u v (lo i) ∧ 0 ≤ h ∧ numerator D u v (hi i) ≤ h^2*v ∧
    ((ε i = 1 ∧ lo (i+1) = l ∧ hi (i+1) = h) ∨
      (ε i = -1 ∧ lo (i+1) = -h ∧ hi (i+1) = -l))

variable {ε lo hi : ℕ → ℤ} {U V D : ℤ}

namespace Enclosure

variable (b : Enclosure ε q U V D lo hi)
include b

public lemma bound (e : i < q) :
    (lo i:ℝ)/(D:ℝ) ≤ scaled (realSigns ε) i (4*(U:ℝ)/(V:ℝ)) ∧
      scaled (realSigns ε) i (4*(U:ℝ)/(V:ℝ)) ≤ (hi i:ℝ)/(D:ℝ) := by
  induction i with
  | zero => simp [b.start.1,b.start.2,scaled]
  | succ i ih =>
    have w : i < q := by omega
    obtain ⟨l,h,hl,hp,hu,d⟩ := b.step i e
    have v : 0 < V := by have := b.pos; have := b.le; omega
    obtain ⟨_,m,n⟩ := sqrt_bounds b.unit b.pos v (ih w).1 (ih w).2 (b.inside _ w) hl hp hu
    rcases d with ⟨z,x,y⟩|⟨z,x,y⟩
    · simp only [x,y,scaled,realSigns,z,Int.cast_one,one_mul]
      exact ⟨m,n⟩
    · simp only [x,y,scaled,realSigns,z,Int.cast_neg,Int.cast_one,neg_one_mul,neg_div]
      exact ⟨neg_le_neg n,neg_le_neg m⟩

public lemma factors (e : i < q) : 0 < factor (realSigns ε) i (4*(U:ℝ)/(V:ℝ)) := by
  have v : 0 < V := by have := b.pos; have := b.le; omega
  have b1 : 0 < (V:ℝ) := by exact_mod_cast v
  have b2 : 0 < (U:ℝ) := by exact_mod_cast b.pos
  have b3 : 0 < (D:ℝ) := by exact_mod_cast b.unit
  have n : 0 < (numerator D U V (lo i):ℝ) := by exact_mod_cast b.inside _ e
  rw [numerator_cast b.unit v] at n
  exact (pos_of_mul_pos_right n (by positivity)).trans_le
    (add_le_add_right (mul_le_mul_of_nonneg_left (b.bound e).1 (by positivity)) _)

public theorem certify (p : Hit a q) (e : ε = letters a q) : 4*β a*(U:ℝ) < (V:ℝ) := by
  refine (factor_test p (by exact_mod_cast b.pos) (by exact_mod_cast b.le)).mp ?_
  intro j l
  have k := b.factors l
  rwa [e,signs_letters] at k

end Enclosure

end Radical

end
end MandelbrotArea.Rigidity.Segment
