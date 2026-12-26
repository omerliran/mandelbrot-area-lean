module

public import MandelbrotArea.RailAvoidMain
public import MandelbrotArea.LaneWordsMatch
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
# Uniform sign alphabet for all inverse critical values
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {a b z w : ℂ} {M N K U V : Set ℂ} {D : ℂ → Set ℂ}
  {χ : ℂ → ℂ → ℂ} {f : DiskFrames N D χ} {p : M ⊆ N}
  {L L' : ℝ → ℂ} {cL : ContinuousOn L (Icc 0 1)} {cL' : ContinuousOn L' (Icc 0 1)}
  {α β α' β' : ℝ} {ω ω' : List C(I,ℂ)}
  {Z T S : Set ℂ} {C R : ℂ → ℂ → ℂ} {γ η : C(I,ℂ)} {A : Finset ℂ} {d : ℕ}
  {x : ℂ} {P : ℂ ≃ₜ ℂ} {m n k : ℕ} {ψ φ : ℂ → ℂ} {s δ : ℝ}
  {G : ℕ → ℂ → ℂ} {b₀ : Sizes}
  {F : DiskFrames (markSet m x P (8*(m+1))) D χ}
  {ξ : List C(I,ℂ)}
open Visits.Rescaling.Span

/-- With a fixed representative of the stopped word, the additional
choices have a finite alphabet independent of the period. -/
public theorem Arrival.sign_bound
    (u : Arrival F (Subset.refl _) cL α a β b ω)
    (l : Layered m x P ψ φ s G k (8*(m+1)) D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (e : MatchWord (markSet m x P (8*(m+1))) ω ξ) :
    let T := railTests (rawBad x (8*(m+1))) D (reachedMarks ξ b)
    (𝒫 T).Finite ∧ (𝒫 T).ncard ≤ 2 ^ (2048 * (reachedMarks ξ b).card) := by
  dsimp only
  rw [← e.reached b]
  have r := u.reached_sub (d.cycle.count d.pos _).1
  have y := rawBad_finite x (8*(m+1))
  exact ⟨(y.subset (railTests_sub _ _ _)).powerset,
    railSigns_bound y (fun _ t => l.rawBad_bound d (r t))⟩

/-- The extended plane map avoids every inverse critical value.
The two physical words may each match a third representative. -/
public theorem Arrival.raw_avoid
    (u : Arrival F (Subset.refl _) cL α a β b ω)
    (v : Arrival F (Subset.refl _) cL' α' a β' b ω')
    (l : Layered m x P ψ φ s G k (8*(m+1)) D)
    (d : MarkedBlock δ b₀ m n x ψ φ s G k P)
    (e : MatchWord (markSet m x P (8*(m+1))) ω ξ)
    (e' : MatchWord (markSet m x P (8*(m+1))) ω' ξ)
    (i : U ⊆ D a) (j : V ⊆ D b) (h : RailPair U V u.path v.path)
    (t : Disjoint (railSet U V u.path v.path) (rawBad x (8*(m+1))))
    (c : HasBranches (rawBad x (8*(m+1))) U C)
    (r : HasBranches (rawBad x (8*(m+1))) V R)
    (y : let T := railTests (rawBad x (8*(m+1))) D (reachedMarks ξ b)
         railSigns T C R u.path = railSigns T C R v.path) :
    Envelope.Avoid (railSet U V u.path v.path) (rawBad x (8*(m+1))) := by
  refine u.trace_avoid v (d.cycle.count d.pos _).1 (e.compare e')
    (rawBad_finite _ _) ((l.bad_inside d le_rfl le_rfl).trans interior_subset) i j h t c r ?_
  rw [e.reached b,e'.reached b]
  exact y

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
