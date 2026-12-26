module

public import MandelbrotArea.PaidArcTest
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
# Every buffered first arrival gives a physical test
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b x z : ℂ} {M Z K W : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames M D χ}
  {C : ℂ → ℂ → ℂ} {s r t y β β' : ℝ}
  {ω ω' ξ : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}
  {T : Finset (List C(I,ℂ))} {h b₁ d j m n k : ℕ}
  {P : ℂ ≃ₜ ℂ} {ψ φ : ℂ → ℂ} {δ s₀ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {B A : Layout (Fin (m+1))}
  {Y : ℂ → Finset (List C(I,ℂ))}
  {ι : DiskFrames (markSet m x P j) D χ}
  {Q : ∀ b ∈ markSet m x P j, DiskRoof (D b) Z}
  {H U J : ℂ → ℂ} {ρ : ℝ}
  {c₀ : List C(I,ℂ) × Set ℂ}
  {f₀ : DiskFrames (markSet m x P (8*(m+1))) D χ}
  {F₀ : ∀ b ∈ markSet m x P (8*(m+1)), DiskRoof (D b) (rawBad x (8*(m+1)))}
  {τ : ℂ → Fin (m+1)} {N : ℕ}
  {δ₀ : ℝ} {R : ℝ}

  {α : ℝ} {L : ℝ → ℂ} {i u : Fin (m+1)}
  {η : C(I,ℂ)} {ν ζ : I → ℂ} {γ ρ₀ ξ₀ : C(I,ℂ)}
  {Q₀ : ℂ → ℂ} {r₀ : ℝ} {J₀ : Set ℝ}
open Visits.Rescaling.Span
variable {Z₀ T₀ K₀ : Set ℂ}
variable [Fintype (Lane A)] {w : SignedLayout A B x P ψ φ s₀ G k} {l₀ : Lane A}
  {μ : ℂ → ℝ} {𝒱 : Set (Set ℂ)}

/-- The one density supplied by the active-sheet count tests each
actual buffered gap to a first target in a signed passage. -/
public theorem SignedLayout.test_gap
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x)
    (g : ∀ j, AnchoredBand B j x (8*(m+1)) w.proj w.radius)
    (pay : ∀ j, (g j).pays A h μ)
    (q : LiftedLane l₀.rep B x (8*(m+1)) (punctured (rawPost x (8*(m+1))) w.radius)
      w.proj U H J₀ i W)
    (v₀ : HitGap l₀.rep B w.proj U J₀ h T₀ (markSet m x P (8*(m+1))) w.disks s r t a b)
    (s₁ : s ∈ bufferedBase (l₀.rep.earlyBase B w.proj U J₀ h T₀)) :
    Tested μ (l₀.rep.leaf s) (Ioo r t) := by
  have h₀ := v₀.hit.first.good
  have p := q.sub h₀
  have c := Passage.leaf_cont p
  obtain ⟨F,ζ,f⟩ := w.chart v d₀ e v₀.gap c
  have z₁ := v₀.essential q.layout c (w.returnsOn (l := l₀) v d₀ e q.recovers p h₀)
  exact v₀.paid c q s₁ f.strip (w.arc_ball (l := l₀) v₀.gap c p)
    (w.gap_labels v₀.gap c).2 (g _) (pay _)
    (f.sheet.over_strip (v.raw_misses d₀) _) f.along (f.high z₁)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
