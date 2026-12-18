module

public import MandelbrotArea.ArbitraryWindows
public import MandelbrotArea.RelativeDimension
public import MandelbrotArea.CoverageFrontier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Positive dimension of covered primitive parameters in every boundary disk

The parameters have genuine nested quadratic-like restrictions,
strictly increasing periods, and a uniform bound on the squared
distance in conformal-radius units. The lower bound is local, at
every boundary point and after any initial period cutoff.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open Imaginary
open scoped ENNReal

@[expose] public def certified (N : ℕ) := {x : ℂ | x ∈ frontier M ∧ PrimitiveInfinite x ∧
  Ample x ∧ ∃ q m, N < q 0 ∧ Relative x q m ∧
    ∃ U : ℕ → ↑components, StrictMono (period ∘ U) ∧
      ∀ j, period (U j) = q j ∧ score x (U j) ≤ 40 ∧
        dist x (central (U j)).val ^ 2 * π ≤ 40*volume.real (U j).val}

public theorem Tree.certified_inside (V : GoodWindow) {N : ℕ} (w : N < V.val.q)
    (v : Word) : choose V v ∈ V.val.box ∩ certified N := by
  have o := relative V v
  obtain ⟨_,e,k⟩ := o.coverage
  exact ⟨root V v,ample_boundary k,e,k,_,_,w,o,o.uniform⟩

public theorem local_dimension {c : ℂ} {r : ℝ} (a : c ∈ frontier M) (p : 0 < r) (N : ℕ) :
    (1:ℝ≥0∞)/57 ≤ dimH (ball c r ∩ certified N) := by
  obtain ⟨W,i,g,k⟩ := windows a p N
  refine (Tree.dimension ⟨W,g⟩).trans (dimH_mono ?_)
  rintro _ ⟨v,rfl⟩
  have z := Tree.certified_inside ⟨W,g⟩ i (encode v)
  exact ⟨k z.1,z.2⟩

public theorem everywhere {c : ℂ} {r : ℝ} (a : c ∈ frontier M) (p : 0 < r) (N : ℕ) :
    ∃ x ∈ ball c r, x ∈ certified N := by
  obtain ⟨W,i,g,k⟩ := windows a p N
  have z := Tree.certified_inside ⟨W,g⟩ i (encode (fun _ ↦ 0))
  exact ⟨_,k z.1,z.2⟩

public theorem certified_null (N : ℕ) : volume (certified N) = 0 := by
  refine measure_mono_null ?_ all_ample_null
  exact fun _ h ↦ h.2.2.1

end
end MandelbrotArea.Periods.Renorm.Landing
