module

public import MandelbrotArea.RailRootArrival
public import MandelbrotArea.DiskPostMain
public import MandelbrotArea.DiskRimMain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Testing just the punctures of visited disks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {a b z w : ℂ} {M N K U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {L L' : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)} {cL' : ContinuousOn L' (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}
  {Z T S : Set ℂ} {C R : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)} {A : Finset ℂ} {d : ℕ}

/-- Only punctures of the indicated disks are tested. -/
@[expose] public def railTests (Z : Set ℂ) (D : ℂ → Set ℂ) (A : Finset ℂ) : Set ℂ :=
  ⋃ a ∈ (A : Set ℂ), D a ∩ Z

public theorem railTests_sub (Z : Set ℂ) (D : ℂ → Set ℂ) (A : Finset ℂ) :
    railTests Z D A ⊆ Z := by
  intro z s
  obtain ⟨_,_,e⟩ := mem_iUnion₂.mp s
  exact e.2

/-- For a fixed family of branch choices this subset encodes the signs
of the transports on a single side of a comparison. -/
@[expose] public def railSigns (T : Set ℂ) (C R : ℂ → ℂ → ℂ) (γ : C(I,ℂ)) :=
  {z ∈ T | positiveStep z (C z) (R z) γ}

public theorem railSigns_mem (T : Set ℂ) (C R : ℂ → ℂ → ℂ) (γ : C(I,ℂ)) :
    railSigns T C R γ ∈ 𝒫 T := fun _ e => e.1

/-- The domains of the fixed branches can be larger than the
connectors of a particular pair. -/
@[expose] public def HasBranches (T U : Set ℂ) (C : ℂ → ℂ → ℂ) : Prop :=
  ∀ z ∈ T, BranchOn z U (C z)

public theorem HasBranches.mono (h : HasBranches T U C)
    (i : S ⊆ T) (j : V ⊆ U) : HasBranches S V C :=
  fun _ s => (h _ (i s)).mono j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
