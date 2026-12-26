module

public import MandelbrotArea.SignedStopLane
public import MandelbrotArea.SignedStopTarget
public import MandelbrotArea.SignedStopCount
public import MandelbrotArea.SignedStopChoose
public import MandelbrotArea.SignedStopStart
public import MandelbrotArea.SignedStopVisits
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
# A period independent signed record bound per physical lane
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

/-- A signed record determines the component over the final target.
The number of available records in the lane is independent of the
number of target disks when the word budget N is uniform. -/
public theorem Lane.signed (l : Lane A)
    (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (v : Layered m x P ψ φ s₀ G k (8*(m+1)) D)
    (u : AtStage A x ψ φ s₀ G k (8*(m+1)))
    (e : ∀ i, A.chart i 0 = (quad x)^[i.val] 0)
    (f₀ : DiskFrames (markSet m x P (8*(m+1))) D χ)
    (F₀ : ∀ b ∈ markSet m x P (8*(m+1)), DiskRoof (D b) (rawBad x (8*(m+1))))
    (q : Projection (punctured (rawPost x (8*(m+1))) ρ) H)
    (p : 0 < ρ) (b : rawPost x (8*(m+1)) ⊆ ball 0 ρ)
    (a₀ : MapsTo (quad x)^[8*(m+1)] (l.rep.start.chart '' l.rep.box) (closedBall 0 ρ))
    (b₀ : ∀ a ∈ markSet m x P (8*(m+1)),
      MapsTo (quad x)^[8*(m+1)] (D a) (B.island (τ a)))
    (g : ∀ i, B.island i ⊆ closedBall 0 ρ)
    (h b₁ : ℕ) (budget : ∀ a ∈ labels m x, (Y a).card ≤ N) :
    Nonempty (SignedLane l.rep f₀ F₀ B τ H h b₁ N Y) := by
  have o := v.floor_raw d u e l.rep
  have r : rawBad x (8*(m+1)) ⊆ roofExceptions F₀ := subset_union_left
  obtain ⟨U,J,L⟩ := l.recover_trimmed q p a₀ o r
  obtain ⟨C,c⟩ := l.floor_branches o
  have disks := v.at_disks u e
  have sub := markSet_mono d.cycle (Nat.zero_le (8*(m+1)))
  obtain ⟨a,y,_,w⟩ := l.rep.fixed_start f₀ disks sub
  have t := (d.cycle.count d.pos (8*(m+1))).1
  have fin := rawBad_finite x (8*(m+1))
  obtain ⟨k,z⟩ := signedRecords_count fin (fun _ i => v.rawBad_bound d i) h b₁ (Y a)
  refine ⟨⟨U,J,L,C,a,y,_,rfl,k,z.trans (Nat.mul_le_mul_right _ (budget a y)),?_,?_⟩⟩
  · intro s h j
    obtain ⟨b,_,c₀,i,β,r⟩ := j.record h t C
    obtain ⟨u,v,g⟩ := r.first
    exact ⟨c₀,by rwa [← w b u s v g],β,by rwa [← w b u s v g]⟩
  · intro c₀ s r β β' j h
    exact j.island h disks sub t ((v.bad_inside d le_rfl le_rfl).trans interior_subset)
      o c L q p b a₀ (b₀ _ j.mark) (g _)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
