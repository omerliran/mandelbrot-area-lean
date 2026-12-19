module

public import MandelbrotArea.RimReturnPlaneDuoSeparate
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
# Extracting isolated pairs in two arbitrary bounded clusters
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
namespace Duo
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

/-- Each pair is only required to be close to its own center. -/
public structure Hit (c : ℂ) (k i j : ℕ) (x : ℂ) (T ε : ℝ) : Prop where
  first : i < j
  last : j ≤ k
  size : ‖x‖ ≤ T
  left : dist (Moment.point c k i) x ≤ ε
  right : dist (Moment.point c k j) x ≤ ε

public lemma Hit.relax (h : Hit c k i j x T ε) (e : ε ≤ d) : Hit c k i j x T d :=
  ⟨h.first,h.last,h.size,h.left.trans e,h.right.trans e⟩

public lemma Hit.extract (Ω : Source c k r ρ A B δ) (h : Hit c k i j x T d)
    (p : 2*d ≤ R) (v : R ≤ 1) (u : 4*d ≤ min (1/A) (R/2)) (a : 2*d*A ≤ ε)
    (e : visits c k j x d = visits c k j x R) :
    ∃ n ∈ visits c k j x R, ∃ m ∈ visits c k j x R,
      Pair c k n m (T+1) (min (1/A) (R/2)) ε := by
  obtain ⟨n,g,m,q,w,S,L⟩ := Moment.split Ω h.last h.first
    (mem_visits.mpr ⟨h.first.le,h.left⟩) (mem_visits.mpr ⟨le_rfl,h.right⟩) p e
  refine ⟨n,g,m,q,w,(mem_visits.mp q).1.trans h.last,S,post_size g h.size v,
    post_size q h.size v,?_,L.trans a⟩
  rw [← e] at g q
  linarith only [u,(mem_visits.mp g).2,(mem_visits.mp q).2,
    dist_triangle_right (Moment.point c k n) (Moment.point c k m) x]

public lemma smaller (l : d ≤ R) : visits c k j x d ⊆ visits c k j x R :=
  fun _ v ↦ mem_visits.mpr ⟨(mem_visits.mp v).1,(mem_visits.mp v).2.trans l⟩

/-- The second neighborhood has had no visits before the first pair was complete. -/
public structure Successive (c : ℂ) (k i j n m : ℕ) (x y : ℂ) (T R ε : ℝ) (N : ℕ) : Prop where
  left : Hit c k i j x T ε
  right : Hit c k n m y T ε
  order : ∀ l ∈ visits c k m y R, j ≤ l
  count : (visits c k j x R).card + (visits c k m y R).card ≤ N

public lemma Successive.relax (h : Successive c k i j n m x y T R ε N)
    (e : ε ≤ t) (l : d ≤ R) : Successive c k i j n m x y T d t N :=
  ⟨h.left.relax e,h.right.relax e,fun _ v ↦ h.order _ (smaller l v),
    (Nat.add_le_add (Finset.card_le_card (smaller l))
      (Finset.card_le_card (smaller l))).trans h.count⟩

public lemma Successive.stable (h : Successive c k i j n m x y T R ε N)
    (l : d ≤ R) (r : N ≤ (visits c k j x d).card + (visits c k m y d).card) :
    visits c k j x d = visits c k j x R ∧ visits c k m y d = visits c k m y R := by
  have A := Finset.card_le_card (smaller (c:=c) (k:=k) (j:=j) (x:=x) l)
  have D := Finset.card_le_card (smaller (c:=c) (k:=k) (j:=m) (x:=y) l)
  have := h.count
  exact ⟨Finset.eq_of_subset_of_card_le (smaller l) (by omega),
    Finset.eq_of_subset_of_card_le (smaller l) (by omega)⟩

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
