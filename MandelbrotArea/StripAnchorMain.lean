module

public import MandelbrotArea.StripAnchorExists
public import MandelbrotArea.StripAnchorRoom
public import MandelbrotArea.StripAnchorJoin
public import MandelbrotArea.StripAnchorTail
public import MandelbrotArea.StripAnchorMatch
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
# Uniqueness of the lifted component attached to the low strip
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
open Visits.Rescaling.Span
variable {P C G F : ℂ → ℂ} {U V W B K Y Z T : Set ℂ}
  {x y z : ℂ} {r R : ℝ} {t : I} {L : I → ℂ} {H : I × I → ℂ}
  {Idx : Type} {A S : Layout Idx} {i : Idx} {Γ : ℂ → ℂ} {δ ε : ℝ}
  {n : ℕ} {a b : I} {φ : I → ℂ}

/-- All points attached through one lifted low strip lie in the
same component over the original closed disk. -/
public theorem StripRoom.attached (d : StripRoom S i V R r δ)
    (q : Projection (punctured V R) P) (k : V.Finite) (p : 0 < R)
    (h : Anchors S P i R Γ)
    (u : AttachedAt S P i r δ Γ x) (v : AttachedAt S P i r δ Γ y) :
    y ∈ islandAt P (S.island i) x := by
  obtain ⟨a,z,j,l⟩ := u
  obtain ⟨b,w,e,m⟩ := v
  exact d.grown.retract q k p a.2 b.2 (l.trans ((d.join p h j e).trans m.symm))

public theorem StripRoom.anchor_in (d : StripRoom S i V R r δ)
    (p : 0 < R) (h : Anchors S P i R Γ) (v : x ∈ band δ) :
    Γ x ∈ overIsland P (S.chart i '' ball 0 r) :=
  by
    obtain ⟨γ,m⟩ := d.join p h v v
    simpa using m 0

/-- Only membership of a final or initial tail in the lifted low
strip is used. Its horizontal coordinate need not converge. -/
public theorem StripRoom.at_zero (d : StripRoom S i V R r δ)
    (p : 0 < R) (h : Anchors S P i R Γ)
    (c : Continuous L) (e : L 0 ∈ overIsland P (S.island i))
    (l : ∀ᶠ t in 𝓝[>] (0:I), L t ∈ Γ '' band δ) :
    AttachedAt S P i r δ Γ (L 0) := by
  have f : L 0 ∈ overIsland P (S.chart i '' ball 0 r) :=
    ⟨e.1,d.grown.contains e.2⟩
  have v : Γ '' band δ ⊆ overIsland P (S.chart i '' ball 0 r) :=
    image_subset_iff.mpr fun _ z => d.anchor_in p h z
  obtain ⟨_,⟨z,w,rfl⟩,u⟩ := tail_join_zero c f (l.mono fun _ j => ⟨v j,j⟩)
  exact ⟨e,z,w,u⟩

public theorem StripRoom.at_one (d : StripRoom S i V R r δ)
    (p : 0 < R) (h : Anchors S P i R Γ)
    (c : Continuous L) (e : L 1 ∈ overIsland P (S.island i))
    (l : ∀ᶠ t in 𝓝[<] (1:I), L t ∈ Γ '' band δ) :
    AttachedAt S P i r δ Γ (L 1) := by
  have f : L 1 ∈ overIsland P (S.chart i '' ball 0 r) :=
    ⟨e.1,d.grown.contains e.2⟩
  have v : Γ '' band δ ⊆ overIsland P (S.chart i '' ball 0 r) :=
    image_subset_iff.mpr fun _ z => d.anchor_in p h z
  obtain ⟨_,⟨z,w,rfl⟩,u⟩ := tail_join_one c f (l.mono fun _ j => ⟨v j,j⟩)
  exact ⟨e,z,w,u⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
