module

public import MandelbrotArea.LiftedFamilyApart
public import MandelbrotArea.LiftedFamilyCompact
public import MandelbrotArea.LiftedFamilyMap
public import MandelbrotArea.LiftedFamilyOutside
public import MandelbrotArea.LiftedFamilyMarked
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
# A single physical disk for each lifted component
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

/-- The image of each lifted component under one inverse sheet lies in
a single physical disk. There is no finiteness assumption on the
family of lifted components. -/
public theorem RawSheet.one_disk (s : RawSheet x n P F)
    (l : Y ∈ B.lifted P) (d : DiskLayer M D) (k : M.Finite)
    (e : (quad x)^[n] ⁻¹' B.region = (⋃ a ∈ M, D a)ᶜ)
    (v : a ∈ M) (j : z ∈ Y) (r : F z ∈ D a) :
    MapsTo F Y (D a) := by
  have b := Layout.lifted_sub l
  have c := (Layout.lifted_path l).isConnected.isPreconnected.image F
    (s.analytic.continuousOn.mono b)
  have t : F '' Y ⊆ ⋃ a ∈ M, D a := by
    rintro _ ⟨w,h,rfl⟩
    by_contra u
    have p : F w ∈ (quad x)^[n] ⁻¹' B.region := by rw [e]; exact u
    rw [mem_preimage,s.over w (b h)] at p
    exact Layout.lifted_exterior l h p
  exact mapsTo_iff_image_subset.mpr (d.stays k c t v (mem_image_of_mem _ j) r)

/-- An island met by the hull must already occur in the original
compact trace. -/
public theorem PuncturedLayout.trace_hit (q : PuncturedLayout B U P)
    (l : Y ∈ B.lifted P) (k : IsCompact K) (b : K ⊆ disk)
    (i : z ∈ Y) (h : z ∈ Envelope.solid K) : (Y ∩ K).Nonempty :=
  not_disjoint_iff_nonempty_inter.mp (fun e => disjoint_left.mp (q.miss l k b e) i h)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
