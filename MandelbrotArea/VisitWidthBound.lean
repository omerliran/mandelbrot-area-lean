module

public import MandelbrotArea.VisitWidthBuffer
public import MandelbrotArea.VisitWidthTest
public import MandelbrotArea.VisitWidthCancel
public import MandelbrotArea.VisitWidthCoefficient
public import MandelbrotArea.VisitWidthSum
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
# The quadratic cost of disjoint tests bounds the width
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
  {V₀ W₀ : Set ℝ} {H₀ : ℝ} {K₁ : Lane A → Set ℝ}

public theorem SignedLayout.lane_test
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x)
    (g : ∀ j, AnchoredBand B j x (8*(m+1)) w.proj w.radius)
    (pay : ∀ j, (g j).pays A h μ)
    (z₀ : w.Data l₀ h Y) :
    ∃ K ⊆ l₀.rep.middle, volume.real (w.earlySet h Y l₀) ≤
      volume.real K + 20*(poolLimit h : ℝ) ∧
      ∀ s ∈ K, TestCount μ (l₀.rep.leaf s) h := by
  obtain ⟨K,a₀,l,b⟩ := SignedLayout.buffer v d₀ e z₀
  refine ⟨K,fun _ p => (a₀ p).1.1,l,?_⟩
  intro s p
  obtain ⟨t,r,V,h₁,h₂,h₃,h₄⟩ := b s p
  obtain ⟨i,W,q⟩ := w.lifted_lane (H := l₀.rep) v d₀ z₀.lift
    (l₀.rep.trimmed_open w.excluded) (fun _ z => Passage.trimmed_base z) (a₀ p).1
  exact SignedLayout.prefix_test (l₀ := l₀) v d₀ e g pay q (a₀ p).1 r h₁ h₂ h₃ h₄

/-- Compare the total lower mass with a single test on all lanes.
The finite buffer cost is independent of all widths. -/
public theorem SignedLayout.width_bound (w : SignedLayout A B x P ψ φ s₀ G k)
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x) (d : 0 < h)
    (c : (((4*h+5)*256:ℕ):ℝ)*2 ≤ (h:ℝ)^2/50)
    (i : Fin (m+1)) : B.width i ≤ visitCeiling h := by
  obtain ⟨j,_,f⟩ := Finset.univ.exists_max_image B.width Finset.univ_nonempty
  have p : ∀ a, B.width a ≤ B.width j := fun a => f a (Finset.mem_univ a)
  obtain ⟨Y,⟨u⟩,lower⟩ := w.mass h d
  obtain ⟨g,μ,b₂,pay⟩ := w.active_charge v d₀ h (B.width j) p
  obtain ⟨K,z₀⟩ := Classical.axiomOfChoice fun l₀ => SignedLayout.lane_test (w := w)
    (Y := Y) (l₀ := l₀) v d₀ e g pay (u l₀)
  have bound := Lane.test_mass A b₂ K (fun l => (z₀ l).1) (fun l => (z₀ l).2.2)
  have hp : 0 < ((m+1 : ℕ):ℝ) := by positivity
  have upper := visit_upper _ _ _ hp.le (B.width_pos j).le c d bound
  have loss := w.loss (Y := Y) (K₁ := K) (h := h) (fun l => (z₀ l).2.1)
  exact (p i).trans (visit_cancel _ _ _ _ hp (lower j) loss upper)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
