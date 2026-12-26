module

public import MandelbrotArea.PaidArcAlign
public import MandelbrotArea.PaidArcEligible
public import MandelbrotArea.PaidArcPatch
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
# Locating a buffered gap inside an active sheet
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
  {R ε : ℝ} {c₀ : List C(I,ℂ) × Set ℂ}
  {h : ℕ} {L : ℝ → ℂ}
  {p q : ℂ} {ω : List C(I,ℂ)} {V H R₀ : Set ℝ}
  {cL : ContinuousOn L (Icc 0 1)}
  {cE : ContinuousOn (E.leaf s) (Icc 0 1)}
  {Z₀ : Set ℂ} {𝒱 : Set (Set ℂ)}
  {θ₁ : Set ℂ → ℝ}
  {w : ℂ} {ι : Type} {m : ℕ}
  {Γ : ℂ → ℂ} {j : Idx} {ζ : I → ℂ}
  {F₁ : ℂ → ℂ}
  {a₀ b₀ : ℂ} {η : C(I,ℂ)} {ρ : ℂ → ℝ} {t₀ : I} {k : ℤ}

/-- After alignment at any interior point of a first-hit gap, its
terminal component is attached to the chosen anchor. The same physical
point is in the open active set of any inverse sheet representing the
arc in the test window. -/
public theorem HitGap.active (v₀ : HitGap E B P G J h T M D s r t a₀ b₀)
    (c : ContinuousOn (E.leaf s) (Icc 0 1))
    (l : LiftedLane E B x n (punctured (rawPost x n) R) P G F J i Y)
    (s₀ : s ∈ bufferedBase (E.earlyBase B P G J h T))
    (f : StripArc B j (quad x)^[n] (v₀.gap.arc c) ζ)
    (b₂ : ∀ u, (quad x)^[n] (v₀.gap.arc c u) ∈ ball 0 R)
    (a₁ : (quad x)^[n] (v₀.gap.arc c 1) ∈ B.island j)
    (g : AnchoredBand B j x n P R)
    (w₀ : t₀ ∈ Ioo 0 1) (u₀ : ζ t₀ ∈ B.testWindow j)
    (e : F₁ (ζ t₀) = v₀.gap.arc c t₀) :
    ζ t₀ ∈ g.active A h F₁ := by
  have j₀ := v₀.hit.first.good
  have p₀ := v₀.gap.arc_physical c (l.sub j₀) j₀
  obtain ⟨Q,d,m₀⟩ := f.align b₂ g l.recovers p₀ w₀
  have stop : (Q ∘ G) (v₀.gap.arc c 1) ∈ Q '' T := by
    rw [v₀.gap.arc_one c]
    exact mem_image_of_mem Q v₀.hit.first.stop
  have a₂ := f.eligible b₂ g (l.recovers.move d) p₀ w₀ m₀ l.layout
    (d.lifted_image v₀.hit.target) stop a₁
  obtain ⟨q,k₀,b₁⟩ := v₀.arc_patch c l d s₀ w₀
  refine ⟨u₀,f.ball_at b₂ w₀,_,a₂,q,?_,?_⟩
  · rwa [e]
  · rwa [e,b₁]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
