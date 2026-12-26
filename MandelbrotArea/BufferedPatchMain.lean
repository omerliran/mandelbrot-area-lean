module

public import MandelbrotArea.BufferedPatchClock
public import MandelbrotArea.BufferedPatchContinuous
public import MandelbrotArea.BufferedPatchImage
public import MandelbrotArea.BufferedPatchMiss
public import MandelbrotArea.BufferedPatchOpen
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
# Openness of the prefix avoidance condition
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {Idx : Type} {A B : Layout Idx} {E : Passage A} {J : Set ℝ}
  {P F G Q : ℂ → ℂ} {U K T W M Z Y : Set ℂ} {D : ℂ → Set ℂ}
  {x y z a : ℂ} {n : ℕ} {i : Idx}
  {s t u v α β : ℝ}
  {b : ℕ} {r τ : ℝ}
  {χ C : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {R : ∀ a ∈ M, DiskRoof (D a) W} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}
  {d : BufferedLane A B x n U P h T} {D₀ : Set (ℂ × I)} {τ₀ : I}

/-- Avoiding a component on the closed prefix is open on the strip.
The full good leaf need not miss it after the chosen position. -/
public theorem BufferedLane.positions_open (d : BufferedLane A B x n U P h T) :
    IsOpen d.positions := by
  let S := rowBand d.base
  let V := d.E.earlyBase B P d.G d.base h T
  let L := (d.G ∘ d.E.start.chart) ∘ railPrefix
  let A₀ := (S ×ˢ (Set.univ : Set I)) ∩ L ⁻¹' (disk \ T)
  have o : IsOpen S := rowBand_open d.data.good
  have op : IsOpen A₀ := d.prefix_cont.isOpen_inter_preimage
    (o.prod isOpen_univ) (d.data.layout.open_outside d.target)
  have e : d.positions = (S ∩ Complex.re ⁻¹' bufferedBase V) ∩
      {z : ℂ | ∀ u : I, (z,u) ∈ A₀} := by
    ext z
    constructor
    · intro m
      refine ⟨⟨m.1,m.2.1⟩,fun u => ⟨⟨m.1,mem_univ u⟩,?_⟩⟩
      exact ⟨d.prefix_into m.1 u,(d.avoid_iff m.1).mp m.2.2 u⟩
    intro m
    exact ⟨m.1.1,m.1.2,(d.avoid_iff m.1.1).mpr fun u => (m.2 u).2.2⟩
  rw [e]
  exact (o.inter ((bufferedBase_open _).preimage Complex.continuous_re)).inter
    (prefix_open op)

public theorem BufferedLane.patch_open (d : BufferedLane A B x n U P h T) :
    IsOpen d.patch := by
  rw [d.patch_image]
  exact d.open_image d.positions_open

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
