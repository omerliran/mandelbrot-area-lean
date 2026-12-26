module

public import MandelbrotArea.LaneRoofMain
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
# A common comparison map on actual paired verticals
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {E : Passage S} {l : Lane S}
  {a b z w : ℂ} {M N K U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {Z T : Set ℂ} {C R : ℂ → ℂ → ℂ} {s r t y : ℝ}
  {L : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}
  {F : ∀ b ∈ M, DiskRoof (D b) Z}

open Visits.Rescaling.Span

/-- The two paths may match a common representative. The bottom
branches are chosen just once for the entire lane. -/
public theorem Arrival.roof_avoid {ξ : List C(I,ℂ)}
    (h : s ∈ E.trimmed (roofExceptions F)) (g : r ∈ E.trimmed (roofExceptions F))
    (u : Arrival f p (Passage.leaf_cont (Passage.trimmed_base h)) 0 a β b ω)
    (v : Arrival f p (Passage.leaf_cont (Passage.trimmed_base g)) 0 a β' b ω')
    (e : s ≠ r) (q : S.AtDisks K D) (i : K ⊆ M)
    (k : M.Finite) (j : Z.Finite) (t : Z ⊆ ⋃ z ∈ M, D z)
    (n : Disjoint E.floorSet Z) (c : HasBranches Z E.floorSet C)
    (m : MatchWord M ω ξ) (m' : MatchWord M ω' ξ)
    (w : let T := railTests Z D (reachedMarks ξ b)
         let B := (F b u.word.ends.2.1.mark).choice
         railSigns T C B u.path = railSigns T C B v.path) :
    let d := F b u.word.ends.2.1.mark
    let V := d.join (E.leaf s β) (E.leaf r β')
    Envelope.Avoid (railSet E.floorSet V u.path v.path) Z := by
  obtain ⟨l,o,y,b⟩ := u.lane_pair h g v e q i n
  refine u.trace_avoid v k (m.compare m') j t
    (u.floor_in (Passage.trimmed_base h) q i) y l o c b ?_
  rw [m.reached,m'.reached]
  exact w

variable {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n k : ℕ} {ψ φ : ℂ → ℂ} {s₀ δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes} {B : Layout (Fin (m+1))}

/-- A single, uncut bottom misses even those inverse critical values
which are not marks. -/
public theorem Layered.floor_raw (l : Layered m x P ψ φ s₀ G k (8*(m+1)) D)
    (d : MarkedBlock δ b₀ m n x ψ φ s₀ G k P)
    (u : AtStage B x ψ φ s₀ G k (8*(m+1)))
    (c : ∀ i, B.chart i 0 = (quad x)^[i.val] 0) (E : Passage B) :
    Disjoint E.floorSet (rawBad x (8*(m+1))) := by
  obtain ⟨z,g,t⟩ := E.floor_edge (l.at_disks u c)
  have a := markSet_mono d.cycle (Nat.zero_le (8*(m+1))) g
  exact disjoint_left.mpr fun _ h v =>
    (l.rim_off d le_rfl a (t h)).2 (l.bad_inside d le_rfl le_rfl v)

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
