module

public import MandelbrotArea.RimReturnPlaneDeliveryHit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Coverage after removing all finite chains of landings
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v : ℂ} {n i j k m : ℕ}
  {r R t s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {V : ↑components}

namespace FlightPressure

open Visits Expansion Julia Envelope Recurrence
open QuadTransfer QuadTransfer.Bands.Test
open Flight Flight.Jet
open scoped Classical

variable {D V₀ : Set ℂ} {F G H E₀ : ℂ → ℂ} {u : ℂ}
variable {N : ℕ} {b₀ : Fin (N+1) → ℂ}
open MandelbrotArea.Univalent
variable {K d η β₁ μ ν ρ θ : ℝ}
variable {ι : Type} {l : Filter ι} {Y : ι → ℂ → ℂ}
variable {T α : ℝ} {p : ℂ}
open Ramified.Landing.FullPull
open Gap Gap.RigidReturn
open Gap.RigidReturn.Sweep.Branches.Power.Diameter
open Sweep.Branches.Power
variable {κ₀ ν₀ : ι → ℕ} {P₀ V₁ : ι → ℂ}
variable {X : ℝ} {Z₀ : ι → ℂ → ℂ} {X₀ : ι → ℝ}
open Punctures
variable {ξ : Type} {q₀ : Filter ξ} {I : ξ → ι} {W : ξ → ℂ}
namespace Chart
namespace Plane
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
variable {a b : ℂ}
namespace Exchange
open Exterior.Sweep
variable {V A₁ A₂ W₀ : Set ℂ} {h₀ ξ₀ L₀ d₀ M₀ : ℝ} {o : ℂ}
open Punctured
variable {r₁ : ι → ℝ} {U₁ : ι → Set ℂ}
variable {Γ : ℝ → ℝ}
namespace Duration
variable {K₀ L₁ : ℝ} {s₀ : ℂ} {τ₁ : ι → ℕ} {G₀ Y₀ : ι → ℂ → ℂ}
open Moment FlightWindow
open QuadTransfer.Bands.Test.Prefix (rate velocity)
open Reach
namespace Delivery
variable {A₀ : Finset ℂ} {β₀ : ℕ → ℂ}


open Duo

public theorem Flow.weaken (f : Flow l c κ₀ S W) (h : O ⊆ S) : Flow l c κ₀ O W := by
  refine ⟨⟨⟨f.opened,h.trans f.inside,f.meets,?_,f.avoids,f.maximum,f.thick⟩,?_⟩,f.back⟩
  · exact fun _ a ↦ ⟨fun i ↦ (f.blocked a).1 (h i),(f.blocked a).2⟩
  exact fun x r N p b ↦ f.disks x r N p (b.trans h)

/-- The set covered by finitely many rounds of uniform landings.
The number of rounds need not be the same for different points. -/
@[expose] public def spread (l : Filter ι) (c : ℂ) (κ₀ : ι → ℕ) (S : Set ℂ) :=
  ⋃ n : ℕ, (fun U ↦ U ∪ (reaches l c κ₀ U ∩ Reach.clear l c κ₀))^[n] S

public lemma start_spread : S ⊆ spread l c κ₀ S := fun _ m ↦ mem_iUnion.mpr ⟨0,m⟩

public theorem Flow.spread (f : Flow l c κ₀ S W) (h : O ⊆ W) :
    Delivery.spread l c κ₀ O ⊆ W := by
  apply iUnion_subset
  intro n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply']
    exact union_subset ih ((inter_subset_inter (Reach.more ih) Subset.rfl).trans f.back)

/-- Only the part of the uncovered set outside the specified set V
is tested, and only near nonisolated excluded positions and at infinity. -/
public structure Test (V U D : Set ℂ) : Prop where
  near : ∀ x, x ∉ D → ¬Isolated D x → x ∈ loose (uncovered V U D)
  far : ∃ R : ℝ, (closedBall 0 R)ᶜ ⊆ loose (uncovered V U D)

public theorem conflict (s : InfiniteReturns c) (b : 1 ≤ B)
    (h : ∀ᶠ i in l, Shielded c (κ₀ i) B)
    (g : Test V (postLimit l c κ₀) (Reach.clear l c κ₀))
    (H : ∀ S ⊆ Reach.clear l c κ₀, IsCompact S → ∃ W, Flow l c κ₀ S W ∧ V ⊆ W) :
    False := by
  let U := loose (uncovered V (postLimit l c κ₀) (Reach.clear l c κ₀))
  obtain ⟨R,r⟩ := g.far
  have k : IsCompact Uᶜ := (isCompact_closedBall (0:ℂ) R).of_isClosed_subset
    loose_open.isClosed_compl (compl_subset_comm.mp r)
  obtain ⟨S,j,v,m⟩ := Polar.compact_control s b h k
    (fun x a n ↦ Classical.byContradiction fun z ↦ a (g.near x n z))
  obtain ⟨W,w,e⟩ := H S j v
  have B : frontier W ⊆ uncovered V (postLimit l c κ₀) (Reach.clear l c κ₀) := by
    intro x a
    refine ⟨fun q ↦ ?_,(w.blocked a).2⟩
    rw [w.opened.frontier_eq] at a
    exact a.2 (e q)
  have u : ∀ x, x ∈ loose (frontier W) := by
    intro x
    by_cases i : x ∈ U
    · obtain ⟨O,o,p,t⟩ := i
      exact ⟨O,o,p,fun I j e ↦ t I (j.trans (inter_subset_inter B Subset.rfl)) e⟩
    exact m w.toProtected Subset.rfl i
  exact w.toWall.not_thin (fun I a b ↦
    loose_separated isClosed_frontier I (fun x i ↦ ⟨a i,u x⟩) b)

/-- No geometry needs to be checked on neighborhoods reaching the
same compact seed in a finite number of rounds. -/
public theorem coverage (L : Ultrafilter ι) (s : InfiniteReturns c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < R)
    (w : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in (L:Filter ι), Trial c B T R N ε (κ₀ i))
    (k : IsCompact S) (u : S ⊆ Reach.clear (L:Filter ι) c κ₀)
    (g : Test (spread (L:Filter ι) c κ₀ S) (postLimit (L:Filter ι) c κ₀)
      (Reach.clear (L:Filter ι) c κ₀)) : Ample c := by
  by_contra h
  have v := (Ultrafilter.frequently_iff_eventually.mp (w 1 one_pos)).mono fun _ i ↦ i.2.1
  apply conflict s b v g
  intro K a d
  obtain ⟨W,H⟩ := necessary L s h b t p w (d.union k) (union_subset a u)
  exact ⟨W,H.weaken subset_union_left,H.spread (subset_union_right.trans H.inside)⟩

end Delivery

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
