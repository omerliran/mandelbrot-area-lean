module

public import MandelbrotArea.RadialSumPackingArea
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
# Packing over all dyadic scales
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

variable {ι : Type} {I : Finset ι} {X : ι → ℂ} {ρ : ι → ℝ}

/-- Relative squared radii cost at most a constant per dyadic shell. -/
public lemma shells (q : 0 < R)
    (u : ∀ i ∈ I, 0 < ρ i ∧ ρ i ≤ dist (X i) p ∧ dist (X i) p ≤ R)
    (d : (I : Set ι).PairwiseDisjoint (fun i ↦ ball (X i) (ρ i)))
    (b : ∀ i ∈ I, R ≤ 2^N*dist (X i) p) :
    ∑ i ∈ I, (ρ i/dist (X i) p)^2 ≤ 16*((N:ℝ)+1) := by
  induction N generalizing R I with
  | zero =>
    simp only [Nat.cast_zero,zero_add,mul_one]
    apply shell q u d
    intro i a
    have l := b i a
    rw [pow_zero,one_mul] at l
    linarith
  | succ N ih =>
    let A i := R/2 ≤ dist (X i) p
    have L := Finset.filter_subset A I
    have J := Finset.filter_subset (fun i ↦ ¬A i) I
    have v := shell q (fun i a ↦ u _ (L a)) (Set.Pairwise.mono L d)
      (fun i a ↦ (Finset.mem_filter.mp a).2)
    have T : ∀ i ∈ I.filter (fun i ↦ ¬A i),
        0 < ρ i ∧ ρ i ≤ dist (X i) p ∧ dist (X i) p ≤ R/2 := by
      intro i a
      obtain ⟨c,l,_⟩ := u _ (J a)
      exact ⟨c,l,le_of_not_ge (Finset.mem_filter.mp a).2⟩
    have h := ih (half_pos q) T (Set.Pairwise.mono J d) (fun i a ↦ by
      have k := b i (J a)
      rw [pow_succ] at k
      linarith only [k])
    rw [← Finset.sum_filter_add_sum_filter_not I A,Nat.cast_succ]
    linarith only [h,v]

end Packing

end
end MandelbrotArea.Periods.Renorm
