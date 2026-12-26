module

public import MandelbrotArea.VisitPoolCount
public import MandelbrotArea.VisitPoolGroup
public import MandelbrotArea.VisitPoolLane
public import MandelbrotArea.VisitPoolUnion
public import MandelbrotArea.VisitPoolTerminal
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
# One finite set of lifted components per lane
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

/-- A single signed record controls all components on every
realization of its prefix, with no regularity of the stopping time. -/
public theorem SignedLayout.one_record
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x) (z₀ : w.Data l₀ h Y) (q : c₀ ∈ z₀.records) :
    let R := usesRecord l₀.rep w.frames w.roof z₀.choice z₀.start c₀
    let V := l₀.rep.prefixPool B w.proj z₀.forward R
    V.Finite ∧ V.ncard ≤ 2 * visitLimit (2^8) h := by
  intro R V
  rcases V.eq_empty_or_nonempty with f | ⟨_,s,t,u,_⟩
  · rw [f,ncard_empty]
    exact ⟨finite_empty,Nat.zero_le _⟩
  obtain ⟨i,W,a₀⟩ := SignedLayout.record_lane v d₀ z₀ u
  obtain ⟨T,t₀,p₀⟩ := SignedLayout.record_target v d₀ z₀ u
  refine a₀.prefix_pool t₀ p₀ ?_
  intro r β j₀
  have h₀ := SignedLayout.record_bounds v d₀ e z₀ q j₀
  exact ⟨h₀.1,h₀.2.2⟩

/-- In one lane, all stopped prefixes can use one finite set of
components whose size is independent of the number of islands. -/
public theorem SignedLayout.visit_pool
    (v : AtStage B x ψ φ s₀ G k 0) (d₀ : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (e : B.marks = Windows.labels m x) (z₀ : w.Data l₀ h Y) :
    ∃ V : Set (Set ℂ), V.Finite ∧ V.ncard ≤ poolLimit h ∧ V ⊆ B.lifted w.proj ∧
      ∀ s ∈ l₀.rep.trimmed (roofExceptions w.roof),
        earlyCode w.frames h (visitLimit (2^8) h) Y (l₀.rep.leaf s) →
        ∃ t ∈ Ioc (0:ℝ) 1,
          let W := l₀.rep.met B w.proj z₀.forward s t
          W ⊆ V ∧ h+1 ≤ W.ncard ∧ W.ncard ≤ visitLimit (2^8) h := by
  let L := fun c₀ => l₀.rep.prefixPool B w.proj z₀.forward
    (usesRecord l₀.rep w.frames w.roof z₀.choice z₀.start c₀)
  obtain ⟨f,u⟩ := pool_union (V := L) z₀.finite (SignedLayout.record_bound z₀)
    (fun _ q => SignedLayout.one_record v d₀ e z₀ q)
  refine ⟨_,f,u,?_,?_⟩
  · intro Z hZ
    obtain ⟨_,_,_,_,_,b⟩ := mem_iUnion₂.mp hZ
    exact b.1
  intro s q g
  obtain ⟨c₀,b,t,j₀⟩ := z₀.cover s q g
  have a₀ := SignedLayout.record_bounds v d₀ e z₀ b j₀
  exact ⟨t,j₀.time,fun _ h₀ => mem_iUnion₂.mpr ⟨c₀,b,s,t,j₀,h₀⟩,a₀.2⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
