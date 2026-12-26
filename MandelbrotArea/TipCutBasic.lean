module

public import MandelbrotArea.ByEndsMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.UrysohnsLemma

/-!
# Moving both cuts in a marked path homotopy
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {M U V O : Set ℂ} {x y z : ℂ} {γ η ρ τ α β ξ : C(I,ℂ)}
  {H F : I × I → ℂ} {W : Set (I × I)} {s t : I}

/-- Motion of a compact middle with its ends in prescribed neighborhoods. -/
public structure TipSquare (O U V : Set ℂ) (η ξ : C(I,ℂ)) (F : I × I → ℂ) : Prop where
  cont : Continuous F
  start : ∀ t, F (0,t) = η t
  finish : ∀ t, F (1,t) = ξ t
  first : ∀ u, F (u,0) ∈ U
  last : ∀ u, F (u,1) ∈ V
  inside : ∀ q, F q ∈ O

@[expose] public def leftCut (s : I) : I :=
  ⟨s.val/4,by constructor <;> linarith [s.2.1,s.2.2]⟩
@[expose] public def rightCut (s : I) : I :=
  ⟨1-s.val/2,by constructor <;> linarith [s.2.1,s.2.2]⟩

/-- Both cuts are good at once. -/
@[expose] public def tipGood (H : I × I → ℂ) (U V : Set ℂ) : Set (I × I) :=
  {q | H (q.1,leftCut q.2) ∈ U ∧ H (q.1,rightCut q.2) ∈ V}

@[expose] public def tipTime (s t : I) : I :=
  ⟨AffineMap.lineMap (leftCut s).val (rightCut s).val t.val,
    (convex_Icc (0:ℝ) 1).lineMap_mem (leftCut s).property (rightCut s).property t.property⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
