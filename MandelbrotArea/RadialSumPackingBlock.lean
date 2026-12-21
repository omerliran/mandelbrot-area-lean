module

public import MandelbrotArea.RadialSumPackingFloor
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Bound

/-!
# Logarithmic sums over one cycle and one period
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Packing
open MandelbrotArea.Periods.Renorm.Access
open Julia Expansion
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h P Q : ℕ}
  {r R t s d ε M₀ B D C δ τ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ} {W : ℕ → ℂ}

@[expose] public def term (c p : ℂ) (m : ℕ) (W : ℕ → ℂ) (n : ℕ) (e : ℕ × ℕ) :=
  jump c p (W e.2) (ratio^index m n e.1)

@[expose] public def work (c p : ℂ) (m h : ℕ) (W : ℕ → ℂ) (n : ℕ) :=
  ∑ e ∈ row m h, ‖term c p m W n e‖^2

@[expose] public def total (c p : ℂ) (m h : ℕ) (W : ℕ → ℂ) (n : ℕ) :=
  ∑ e ∈ row m h, term c p m W n e

public lemma total_bound (c p : ℂ) (m h : ℕ) (W : ℕ → ℂ) (n : ℕ) :
    ‖total c p m h W n‖^2 ≤ (width m:ℝ)*(h:ℝ)*work c p m h W n := by
  have a := Finset.sum_mul_sq_le_sq_mul_sq (row m h) (fun _ ↦ (1:ℝ))
    (fun e ↦ ‖term c p m W n e‖)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at a
  rw [show (row m h).card = width m*h by simp [row],Nat.cast_mul] at a
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans a

public lemma block_disjoint (A : State m h W c p) (o : Clear W h N)
    {I : Finset ℕ} (b : ∀ n ∈ I, N ≤ n) :
    ((I ×ˢ row m h : Finset _) : Set (ℕ × ℕ × ℕ)).PairwiseDisjoint
      (fun i ↦ tile c W (pointAt m i)) := by
  intro u e v l d
  obtain ⟨a,r⟩ := Finset.mem_product.mp (show u ∈ I ×ˢ row m h from e)
  obtain ⟨k,t⟩ := Finset.mem_product.mp (show v ∈ I ×ˢ row m h from l)
  exact disjoint A.mem A.toAngles
    (o.mono ((b _ a).trans (index_le A.positive _ _)))
    (o.mono ((b _ k).trans (index_le A.positive _ _)))
    (row_mem.mp r).2 (row_mem.mp t).2 (pointAt_ne r t d)

end Packing

end
end MandelbrotArea.Periods.Renorm
