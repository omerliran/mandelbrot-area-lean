module

public import MandelbrotArea.TileGrowthSeparate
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
# Large connected sets meeting the postcritical set
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

/-- A common lower diameter bound survives intersection. -/
public theorem nested_size {S : ℕ → Set ℂ} (p : ∀ n, IsCompact (S n))
    (c₀ : ∀ n, (S n).Nonempty) (g : ∀ n, S (n+1) ⊆ S n)
    (d : ∀ n, t ≤ diam (S n)) :
    IsCompact (⋂ n, S n) ∧ t ≤ diam (⋂ n, S n) := by
  have K := (p 0).of_isClosed_subset (isClosed_iInter (fun n ↦ (p n).isClosed))
    (iInter_subset S 0)
  let P := {z : ℂ × ℂ | t ≤ dist z.1 z.2}
  have D : IsClosed P := isClosed_le continuous_const (continuous_fst.dist continuous_snd)
  let W := fun n ↦ (S n ×ˢ S n) ∩ P
  have F (n : ℕ) : IsCompact (W n) := ((p n).prod (p n)).inter_right D
  have A (n : ℕ) : (W n).Nonempty := by
    obtain ⟨x,X,y,Y,H⟩ := endpoints (p n) (c₀ n)
    exact ⟨(x,y),⟨X,Y⟩,(d n).trans H.ge⟩
  obtain ⟨⟨x,y⟩,H⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed W
    (fun n _ h ↦ ⟨⟨g n h.1.1,g n h.1.2⟩,h.2⟩) A (F 0) (fun i ↦ (F i).isClosed)
  have X : x ∈ ⋂ n, S n := mem_iInter.mpr (fun n ↦ (mem_iInter.mp H n).1.1)
  have Y : y ∈ ⋂ n, S n := mem_iInter.mpr (fun n ↦ (mem_iInter.mp H n).1.2)
  exact ⟨K,(show t ≤ dist x y from (mem_iInter.mp H 0).2).trans
    (dist_le_diam_of_mem K.isBounded X Y)⟩

namespace BranchTile

public lemma touches (a : BranchTile c t) : (a.region ∩ orbitSet c).Nonempty :=
  ⟨point c 0 (a.index.val+1),⟨_,a.level.critical,rfl⟩,subset_closure ⟨_,rfl⟩⟩

public theorem survives (s : InfiniteReturns c) (a : BranchTile c t) (ω : ℕ → Bool) :
    IsCompact (limitSet s a ω) ∧ IsConnected (limitSet s a ω) ∧
    t ≤ diam (limitSet s a ω) ∧ (limitSet s a ω ∩ orbitSet c).Nonempty := by
  let S := fun i ↦ (chain s a ω i).region
  have W (i) : S (i+1) ⊆ S i := (step s a ω i).2
  have C (i) : IsCompact (S i) := (chain s a ω i).compact
  have D (i) : IsConnected (S i) := (chain s a ω i).connected
  have B₀ (i) := (C i).inter_right (orbitSet_compact s).isClosed
  obtain ⟨z,Z⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i ↦ S i ∩ orbitSet c) (fun i _ h ↦ ⟨W i h.1,h.2⟩)
    (fun i ↦ (chain s a ω i).touches) (B₀ 0) (fun i ↦ (B₀ i).isClosed)
  have X : z ∈ limitSet s a ω := mem_iInter.mpr fun i ↦ (mem_iInter.mp Z i).1
  obtain ⟨K,H⟩ := nested_size C (fun i ↦ (D i).nonempty) W
    (fun i ↦ (chain s a ω i).wide.le)
  exact ⟨K,⟨⟨z,X⟩,nested_preconnected W C (fun i ↦ (D i).isPreconnected)⟩,H,
    z,X,(mem_iInter.mp Z 0).2⟩

end BranchTile

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
