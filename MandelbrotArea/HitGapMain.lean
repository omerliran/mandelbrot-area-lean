module

public import MandelbrotArea.HitGapChange
public import MandelbrotArea.HitGapDisjoint
public import MandelbrotArea.HitGapTrace
public import MandelbrotArea.HitGapTest
public import MandelbrotArea.HitGapCount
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
# Energy tests on disjoint arrival gaps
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
  {ρ : ℂ → ℝ} {a₀ a₁ b₀ b₁ : ℂ} {η : C(I,ℂ)} {ζ : I → ℂ}

/-- A physical majorant along an entire high-to-low gap suffices for
the real-time energy test on the open gap. -/
public theorem StripArc.tested (g : StripArc B i Q η ζ) (u₀ : HighDeparture ζ)
    (e : EqOn (F ∘ ζ) η (Ioo 0 1)) (l : r < t) (q₁ : ∀ u : I, η u = L (leafTime r t u))
    (b₂ : StripMap F)
    (m : ∀ u ∈ Ioo (0:I) 1, stripWeight F (ζ u) ≤ ρ (F (ζ u))) :
    Tested ρ L (Ioo r t) := by
  obtain ⟨Z,h₀⟩ := g.trace u₀ e l q₁
  exact ⟨isOpen_Ioo,F,_,Z,b₂.test_on g.into m,h₀⟩

/-- Apply a single density to the distinct open gaps before each of
the chosen targets. Shared endpoints cause no overlap. -/
public theorem LiftedLane.test_targets [Finite Idx]
    (d : LiftedLane E B x n U P G F J i Y) (p₀ : DiskMatch B x n M D)
    (k : 𝒱.Finite) (l : h ≤ 𝒱.ncard) (u₀ : ∀ T ∈ 𝒱, ∃ t, EarlyHit E B P G J h T s t)
    (tests : ∀ T ∈ 𝒱, ∀ r t a b, HitGap E B P G J h T M D s r t a b →
      Tested ρ (E.leaf s) (Ioo r t)) :
    TestCount ρ (E.leaf s) h := by
  let R₁ := fun T W => ∃ r t a b, HitGap E B P G J h T M D s r t a b ∧ W = Ioo r t
  refine tested_targets k l R₁ ?_ ?_
  · intro T m
    obtain ⟨t,h₀⟩ := u₀ T m
    obtain ⟨r,a,b,g⟩ := h₀.hit_gap d p₀
    exact ⟨Ioo r t,⟨r,t,a,b,g,rfl⟩,g.sub,tests T m r t a b g⟩
  rintro T _ Z _ e _ _ ⟨_,_,_,_,g,rfl⟩ ⟨_,_,_,_,q₀,rfl⟩
  exact g.disjoint q₀ d.layout e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
