module

public import MandelbrotArea.LiftedVisitMain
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
# Matching physical visits with lifted components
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

/-- Physical components of the full inverse image under the raw
iterate. The number of disks may depend on the period. -/
public structure DiskMatch (B : Layout Idx) (x : ℂ) (n : ℕ)
    (M : Set ℂ) (D : ℂ → Set ℂ) : Prop where
  layer : DiskLayer M D
  finite : M.Finite
  outside : (quad x)^[n] ⁻¹' B.region = (⋃ a ∈ M, D a)ᶜ
  maps : ∀ a ∈ M, ∃ i, MapsTo (quad x)^[n] (D a) (B.island i)

/-- A physical visit determines a particular lifted component
after the lift and the time of contact have been specified. -/
public theorem DiskMatch.through (p : DiskMatch B x n M D)
    (c : RawSheet x n P F) (z₀ : z ∈ disk)
    (m : a ∈ M) (j : F z ∈ D a) :
    ∃ T ∈ B.lifted P, z ∈ T ∧ MapsTo F T (D a) := by
  obtain ⟨i,w⟩ := p.maps a m
  have t : z ∈ overIsland P (B.island i) :=
    ⟨z₀, by rw [mem_preimage,← c.over z z₀]; exact w j⟩
  have v := Layout.lifted_contains t
  exact ⟨_,v,islandAt_self t,c.one_disk v p.layer p.finite p.outside m (islandAt_self t) j⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
