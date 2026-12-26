module

public import MandelbrotArea.GapStripLift
public import MandelbrotArea.GapStripEnds
public import MandelbrotArea.GapStripClass
public import MandelbrotArea.GapStripPhysical
public import MandelbrotArea.GapStripRoom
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
# Peripheral gaps preserve the lifted component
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

variable [Fintype (Lane A)]

/-- Normalize every actual gap at its arrival island, using the same
ordinary lift for the capped class and for the raw polynomial. -/
public theorem SignedLayout.chart (w : SignedLayout A B x P ψ φ s₀ G k)
    (v : AtStage B x ψ φ s₀ G k 0) (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x)
    (g : DiskGap (markSet m x P (8*(m+1))) w.disks L α β a b)
    (c : ContinuousOn L (Icc 0 1)) :
    ∃ H ζ, GapChart B (w.label a) (w.label b) (quad x)^[8*(m+1)]
      (markSet m x P (8*(m+1))) (g.arc c) (g.path c w.frames (Subset.refl _)) H ζ := by
  obtain ⟨H,ν,p,q⟩ := g.lifts c w.layer v d e le_rfl
  obtain ⟨X,Y,f₁,f₂,l,u,h⟩ := g.strip_ends c w.layer v d e w.frames
    (i := w.label a) (u := w.label b) (w.labels a g.left.mark).1
    (w.labels b g.right.mark).1 p
  exact p.chart_of_class q v d e f₁ f₂ l u h

/-- Peripheral gaps preserve the actual component in any recovered
lane. In particular this is true through every quiet connector. -/
public theorem SignedLayout.returnsOn (w : SignedLayout A B x P ψ φ s₀ G k)
    (v : AtStage B x ψ φ s₀ G k 0) (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x) {l : Lane A}
    (q : Recovered x (8*(m+1)) w.proj (l.rep.physical J₀) U H)
    (p : s ∈ l.rep.baseInterval) (j₀ : s ∈ J₀) :
    ReturnsOn l.rep B w.proj U s w.frames := by
  intro c α β a b g y Y z z₀
  obtain ⟨F,ζ,h⟩ := w.chart v d e g c
  obtain ⟨eq,low⟩ := h.low y
  obtain ⟨r,ε,t⟩ := w.aux.room v d (w.label b)
  let V := U ∘ g.arc c
  have m₀ := g.arc_physical c p j₀
  have hc : Continuous V := q.lift.cont.comp_continuous (g.arc c).continuous m₀
  have into : ∀ t, V t ∈ disk := fun t => q.lift.into (m₀ t)
  have proj : ∀ t, w.proj (V t) = (quad x)^[8*(m+1)] (g.arc c t) :=
    fun t => q.lift.proj _ (m₀ t)
  have ball₀ : MapsTo (w.proj ∘ V) (Ioo 0 1) (ball 0 w.radius) := by
    intro t _
    rw [comp_apply,proj]
    exact w.arc_ball (l := l) g c p t
  obtain ⟨a₀,a₁⟩ := w.gap_labels g c
  rw [eq,← proj] at a₀
  rw [← proj] at a₁
  have h₀ := h.strip.returns low t w.aux.pos w.aux.proj (rawPost_finite _ _)
    w.aux.post (v.raw_misses d) hc into proj ball₀ a₀ a₁
  have start : V 0 = l.rep.rise U s α := congrArg U (g.arc_zero c)
  have finish : V 1 = l.rep.rise U s β := congrArg U (g.arc_one c)
  rw [← start] at z₀
  rw [← finish,(w.punctured_layout v d).through z z₀ a₀]
  exact h₀

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
