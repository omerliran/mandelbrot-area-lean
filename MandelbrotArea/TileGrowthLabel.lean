module

public import MandelbrotArea.TileGrowthFamily
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Labels of connected subsets of the common tower
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- A connected subset of the common tower must stay within one
label at every individual level. -/
public lemma same_label (s : InfiniteReturns c) (h : Level c q U V)
    (u : S ⊆ core c) (b : IsPreconnected S) (p : i < q) (v : j < q)
    (a : x ∈ S) (d : y ∈ S) (e : x ∈ tile c q U i) (f : y ∈ tile c q U j) :
    i = j := by
  by_contra w
  let R := (Finset.range q).erase i
  let Z := ⋃ l ∈ R, tile c q U l
  have G : IsClosed Z := R.finite_toSet.isClosed_biUnion fun l _ ↦
    (tile_compact h l).isClosed
  have C : S ⊆ tile c q U i ∪ Z := by
    intro z H
    obtain ⟨l,t,r⟩ := u H _ _ _ h
    by_cases A : l = i
    · subst l
      exact Or.inl r
    exact Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_erase.mpr ⟨A,Finset.mem_range.mpr t⟩,r⟩)
  have K : y ∈ Z := mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨Ne.symm w,Finset.mem_range.mpr v⟩,f⟩
  obtain ⟨z,H,I,J⟩ := isPreconnected_closed_iff.mp b _ _ (tile_compact h i).isClosed G C
    ⟨x,a,e⟩ ⟨y,d,K⟩
  obtain ⟨l,Y,A⟩ := mem_iUnion₂.mp J
  obtain ⟨B₀,L₀⟩ := Finset.mem_erase.mp Y
  exact core_aperiodic s (u H) h.pos
    (point_contact h (Finset.mem_range.mp L₀) p B₀ A I)

public lemma same_positive (s : InfiniteReturns c) (h : Level c q U V)
    (u : S ⊆ core c) (b : IsPreconnected S) (i j : Fin q)
    (a : x ∈ S) (d : y ∈ S) (e : x ∈ tile c q U (i.val+1))
    (f : y ∈ tile c q U (j.val+1)) :
    i = j := by
  have r := same_label s h u b (Nat.mod_lt _ h.pos) (Nat.mod_lt _ h.pos)
    a d (tile_mod e) (tile_mod f)
  have m : i.val ≡ j.val [MOD q] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) r
  exact Fin.ext (m.eq_of_lt_of_lt i.isLt j.isLt)

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
