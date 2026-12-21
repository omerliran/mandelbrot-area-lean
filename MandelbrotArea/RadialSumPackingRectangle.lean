module

public import MandelbrotArea.RadialSumPackingBlock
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
# The energy bound for all rays in a finite range of periods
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

public theorem block_energy (A : State m h W c p) (o : Clear W h N) (v : 1 ≤ D)
    {I : Finset ℕ} (b : ∀ n ∈ I, N ≤ n) (k : ∀ n ∈ I, ∀ e ∈ row m h,
      dist (X c m W n e.1 e.2) p ≤ 1 ∧ 1 ≤ D*dist (X c m W n e.1 e.2) p) :
    ∑ n ∈ I, work c p m h W n ≤ 384^2*(16*(Real.log D/Real.log 2+2)) := by
  let J (i : ℕ × ℕ × ℕ) := term c p m W i.1 i.2
  let T i := spot c W (pointAt m i)
  let r i := size c W (pointAt m i)
  have e : (∑ i ∈ I ×ˢ row m h, ‖J i‖^2) = ∑ n ∈ I, work c p m h W n :=
    Finset.sum_product _ _ _
  rw [← e]
  apply energy (p:=p) (J:=J) (X:=T) (ρ:=r) zero_lt_one v _ (block_disjoint A o b)
  · intro i y
    obtain ⟨j,l⟩ := Finset.mem_product.mp y
    exact (k _ j _ l).2
  · intro i y
    have u := o.mono ((b _ (Finset.mem_product.mp y).1).trans (index_le A.positive i.1 i.2.1))
    exact jump_bound A.mem (A.unit i.2.2) (pow_pos ratio_pos _) u.small A.filled
  intro i y
  obtain ⟨j,l⟩ := Finset.mem_product.mp y
  have u := o.mono ((b _ j).trans (index_le A.positive i.1 i.2.1))
  have f : 0 < r i := radius_pos A.mem (A.unit i.2.2) (pow_pos ratio_pos _) u.small
  have t : 2048 * r i ≤ dist (T i) p := far A.mem (A.unit i.2.2)
    (pow_pos ratio_pos _) u.small A.filled
  exact ⟨f,by linarith only [f,t],(k _ j _ l).1⟩

end Packing

end
end MandelbrotArea.Periods.Renorm
