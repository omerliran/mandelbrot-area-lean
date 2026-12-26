module

public import MandelbrotArea.PathHistoryLift
public import MandelbrotArea.PathHistoryDiagram
public import MandelbrotArea.PathHistoryEdge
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
# Sixteen crossing centers and actual significant occurrences
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {x a b c y z w : ℂ} {C R : ℂ → ℂ} {P : ℂ ≃ₜ ℂ} {K U Y : Set ℂ}
  {m n h j i k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ} {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {D E J : ℂ → Set ℂ} {u : ℂ → ℂ} {M : Set ℂ}
  {T : ℂ → ℂ} {q : ℕ}
  {r l : ℕ}
  {B : Layout (Fin (m+1))}
  {ρ η γ ξ : C(I,ℂ)} {V : Set ℂ} {t : I} {χ : ℂ → ℂ → ℂ}
  {A : ℂ → ℂ → C(I,ℂ)}
  {L : ℝ → ℂ} {α β α₁ β₁ : ℝ} {N : Set ℂ}
  {ε ζ : ℝ}
  {u₁ u₂ : ℝ × ℝ} {f : DiskFrames N D χ} {p : M ⊆ N} {cL : ContinuousOn L (Icc 0 1)}
  {ω ω' : List C(I,ℂ)}
  {τ : ℝ} {e : K ⊆ M}
  {W : Set ℂ} {s₁ s₂ : ℝ}
  {L' : ℝ → ℂ} {cL' : ContinuousOn L' (Icc 0 1)}
  {α' β' : ℝ} {a' b' : ℂ} {X : Set C(I,ℂ)}
  {F : Set (ℝ → ℂ)} {a₀ : ℝ}
  {d : DiskFrames (markSet m x P h) D χ} {H : Set (Lane B)}

/-- One-step realization and avoidance of loops for the actual projected
paths through depth four periods. A base lane is needed only for the
significant gaps, at depths up to eight periods. -/
public theorem projectedGaps_family
    {d : DiskFrames (markSet m x P (8*(m+1))) D χ}
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (apart : Pairwise (fun i j => Disjoint (B.island i) (B.island j)))
    (e : B.marks = labels m x)
    (v : labels m x ⊆ K) (i : (a₀:ℂ) ∉ K)
    (o : Framed (invertAt a₀ '' labels m x) (invertAt a₀ '' K))
    (w : Depicts (labels m x) K (B.carried univ))
    (base : ∀ j ≤ 8*(m+1), ∀ γ ∈ projectedGaps d F j,
      ∃ l : Lane B × Bool, Lane.carries l γ) :
    ∃ H : Set (Lane B), CrossingFamily m x P K a₀ (B.carried H) ∧
      ∀ j ≤ 4*(m+1), projectedGaps d F j ⊆ B.carried H := by
  obtain ⟨H,y,t⟩ := Layout.realized_history apart e base
    (fun _ h _ u => projectedGaps_step z h u)
  exact ⟨H,Layout.crossing_family z apart e v i o w y,t⟩

public theorem PhysicalWord.strand_walk
    {p : markSet m x P j ⊆ markSet m x P h}
    (v : PhysicalWord d p cL α a β b ω)
    (w : CrossingFamily m x P K a₀ X) (q : L ∈ F)
    (i : projectedGaps d F j ⊆ X) :
    Steps (strand x P X j) a ω.length b :=
  v.walk.mono (fun _ _ u => v.to_strand w q i u)

/-- One crossing selection at depth four periods works for every
representative walk with these two endpoints. -/
public theorem PhysicalWord.sixteen
    {p : markSet m x P (4*(m+1)) ⊆ markSet m x P h}
    (v : PhysicalWord d p cL α a β b ω)
    (w : CrossingFamily m x P K a₀ X) (q : L ∈ F)
    (i : projectedGaps d F (4*(m+1)) ⊆ X)
    (z : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (u : a ∈ labels m x) (r : b ∈ labels m x) (ne : a ≠ b) :
    DistinctEndsUp m x P X (4*(m+1)) ∧
    ∃ (V : Finset ℂ) (E : ℂ → Set ℂ), 16 ≤ V.card ∧
      Crossings (strand x P X (4*(m+1))) a b (P ∘ quad x)^[4*(m+1)] V E := by
  obtain ⟨s,V,E,j,t,-⟩ := z.crossings w.labels_mem w.pole w.framed w.diagram w.realized
    u r ne 4 (v.strand_walk w q i)
  exact ⟨s,V,E,j,t⟩

/-- For each selected crossing use a genuine significant gap whose
starting mark is the specified center. -/
public theorem PhysicalWord.crossing_gap {V : Finset ℂ}
    {p : markSet m x P j ⊆ markSet m x P h}
    (v : PhysicalWord d p cL α a β b ω)
    (w : CrossingFamily m x P K a₀ X) (q : L ∈ F)
    (i : projectedGaps d F j ⊆ X)
    (z : Crossings (strand x P X j) a b (P ∘ quad x)^[j] V E)
    (u : y ∈ V) :
    ∃ r ∈ E y, ∃ s t, α ≤ s ∧ t ≤ β ∧
      ∃ g : DiskGap (markSet m x P j) D L s t y r, g.essential cL d p := by
  obtain ⟨r,h,g⟩ := z.hit (fun _ _ b => v.to_strand w q i b) v.walk y u
  exact ⟨r,h,v.edge g⟩

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
