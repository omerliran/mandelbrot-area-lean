module

public import MandelbrotArea.SpokeRoof
public import MandelbrotArea.SpokeBranch
public import MandelbrotArea.SpokeCenter
public import MandelbrotArea.SpokeDistinct
public import MandelbrotArea.SpokeFamily
public import MandelbrotArea.SpokeFinite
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
# Common branches for radial connectors on a punctured closed disk
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {a b z w x y : ℂ} {K Z U V T : Set ℂ} {C F G : ℂ → ℂ}
  {R : ℂ → ℂ → ℂ} {t r : I} {γ : C(I,ℂ)}

public theorem DiskRoof.join_branches (d : DiskRoof K Z) (u : d.good z) (v : d.good w) :
    HasBranches Z (d.join z w) d.choice :=
  (d.branch z u.1 u.2).union (d.branch w v.1 v.2) (d.compact u) (d.compact v)

public theorem DiskRoof.join_path (d : DiskRoof K Z) (u : d.good z) (v : d.good w) :
    IsPathConnected (d.join z w) :=
  (d.path u).union (d.path v) ⟨_,spoke_center d.chart z,spoke_center d.chart w⟩

/-- Fix the value over the common center before any endpoints are
selected. Continuity along each spoke suffices for every finite pair. -/
public theorem ClosedChart.spoke_branches (d : ClosedChart C K) (Z : Set ℂ) :
    ∃ R, ∀ z ∈ frontier K, z ∉ spoiled C K Z → HasBranches Z (spoke C z) R := by
  let T := frontier K \ spoiled C K Z
  have local_choice (a : ℂ) (s : a ∈ Z) : ∃ G, ∀ z ∈ T, BranchOn a (spoke C z) G := by
    obtain ⟨y,m⟩ := IsAlgClosed.exists_pow_nat_eq (C 0 - a) (n := 2) (by decide)
    refine branch_family (x := C 0) (y := y) (A := spoke C) ?_
      (fun _ u _ v _ j l q => d.spoke_unique u.1 v.1 j l q)
    intro z h
    let p := d.radiusPath (d.compact.isClosed.frontier_subset h.1)
    have start : p 0 = C 0 := by simp [p,ClosedChart.radiusPath,closedCoord]
    have n : a ∉ range p := fun f => disjoint_left.mp (spoke_off h.1 h.2) f s
    obtain ⟨F,b,u⟩ := prescribed_branch (d.spoke_inj h.1) n (by rw [m,start])
    exact ⟨F,b,by rw [← start]; exact u⟩
  choose! R h using local_choice
  exact ⟨R,fun z b n a s => h a s z ⟨b,n⟩⟩

/-- One choice on the whole terminal disk, excluding only finitely
many points of its rim. -/
public theorem ClosedChart.roof (d : ClosedChart C K) (s : Z.Finite) :
    Nonempty (DiskRoof K Z) := by
  obtain ⟨F,v,h⟩ := d.off_center s
  obtain ⟨R,e⟩ := v.spoke_branches Z
  exact ⟨⟨F,v,h,spoiled_finite s h
    (fun _ i _ j _ l t n => v.spoke_unique i j l t n),R,e⟩⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
