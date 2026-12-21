module

public import MandelbrotArea.SurgeryCopiesScore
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coverage for arbitrarily close marked centers
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal ComplexConjugate

namespace MandelbrotArea.Periods.Surgery
noncomputable section

namespace Copies

variable {c x y z w v a u : ℂ} {n i j m : ℕ}
  {r R t b s τ L C P B K ε δ k : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h H : ℂ ≃ₜ ℂ} {V : ↑components}
  {D : PlaneMap}

open Complex (I)

/-- The only specified orbit in the copy is at its center. -/
@[expose] public def Mark (c : ℂ) (H : ℂ ≃ₜ ℂ) : Prop :=
  H 0 ∈ centers ∧ MapsTo H (ball (0:ℂ) (1/4)) M ∧ c ∈ H '' ball (0:ℂ) (5/2)

@[expose] public def Cluster (c : ℂ) : Prop :=
  ∃ K, ∀ ε > 0, ∃ H : ℂ ≃ₜ ℂ, Limit K H ∧ Mark c H ∧ dist (H 0) c < ε

public lemma Mark.score (s : Mark c H) (v : Limit K H) :
    ∃ V : ↑components, (central V).val = H 0 ∧ Periods.score c V ≤ factor K ^ 2 := by
  obtain ⟨e,u,x,p,rfl⟩ := s
  exact v.score_le (mem_ball_zero_iff.mp p).le u e

public theorem Cluster.infinite (s : Cluster c) (e : c ∉ centers) :
    ∃ B : ℝ, 0 < B ∧ {V : ↑components | score c V ≤ B}.Infinite := by
  obtain ⟨K,f⟩ := s
  refine ⟨factor K ^ 2,sq_pos_of_pos (factor_pos K),?_⟩
  intro d
  let E := (fun V ↦ (central V).val) '' {V : ↑components | score c V ≤ factor K ^ 2}
  have b : c ∉ E := by
    rintro ⟨V,_,rfl⟩
    exact e (central V).property
  obtain ⟨ε,p,h⟩ := Metric.mem_nhds_iff.mp
    ((d.image (fun V ↦ (central V).val)).isClosed.isOpen_compl.mem_nhds b)
  obtain ⟨H,w,z,l⟩ := f ε p
  obtain ⟨V,g,y⟩ := z.score w
  exact h (mem_ball.mpr l) ⟨V,y,g⟩

public theorem Cluster.ample (s : Cluster c) (e : c ∉ centers) : Ample c := by
  obtain ⟨B,p,i⟩ := s.infinite e
  let u := i.natEmbedding _
  refine ample_of_scores (fun j ↦ (u j).val) (Subtype.val_injective.comp u.injective) p
    (fun j ↦ le_trans (show score c (u j).val ≤ B from (u j).property) ?_)
  exact le_mul_of_one_le_right p.le (le_add_of_nonneg_left (by positivity))
end Copies
end
end MandelbrotArea.Periods.Surgery
