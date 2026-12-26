module

public import MandelbrotArea.PrimaryLiftAround
public import MandelbrotArea.PrimaryLiftNested
public import MandelbrotArea.PrimaryLiftInvariant
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Uniform confinement inside one initial physical piece
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}

/-- A compact middle path outside the invariant cores has one depth
working simultaneously for every iterate and every starting residue.
Any lift starting that deep stays in the initial disk at this residue. -/
public theorem Tower.confined (h : Tower b m c ψ φ s G) (p : 0 < m)
    (q : ∀ t, γ t ∉ cores m c ψ φ s G) :
    ∀ᶠ j in atTop, ∀ i ≤ m, ∀ {n : ℕ} {η : C(I,ℂ)}, Over c n η γ →
      η 0 ∈ piece m c ψ φ s G i j → ∀ t, η t ∈ interior (piece m c ψ φ s G i 0) := by
  apply (eventually_all_finite (finite_Iic m)).mpr
  intro i l
  let D := interior (piece m c ψ φ s G i 0)
  let W : Set ℂ := {z | ∀ t : I, ∀ {n : ℕ} {η : C(I,ℂ)}, Over c n η γ → η 0 = z → η t ∈ D}
  have sub : core m c ψ φ s G i ⊆ interior W := by
    intro a k
    have v : a ∈ cores m c ψ φ s G := mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨l,k⟩⟩
    exact mem_interior_iff_mem_nhds.mpr ((h.omitted p).stay q v
      (isOpen_interior.mem_nhds (h.inside l 0 k)))
  filter_upwards [h.near l isOpen_interior sub] with j z
  intro n η d g t
  exact (show η 0 ∈ W from interior_subset (z g)) t d rfl

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
