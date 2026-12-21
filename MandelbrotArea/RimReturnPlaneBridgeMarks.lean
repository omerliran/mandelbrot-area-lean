module

public import MandelbrotArea.RimReturnPlaneBridgeCompact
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
# Counting positive visits of one test point in an arbitrary region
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
namespace Ordered
open Survivor Univalent.Punctured
variable {V₂ : ℕ → ℂ} {J₀ : Finset ℕ} {G₂ : ℕ → ℂ → ℂ}
variable {F₀ : ℂ → ℂ} {p₀ q₁ : ℂ}
open Continuation Duo
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}

/-- A shift of the inverse disk to the common test point x.
Zero must be omitted strictly before the terminal time.
The order of the corresponding inverse is n-i. -/
public structure Mark (c x u : ℂ) (n : ℕ) (W : Set ℂ) (δ : ℝ)
    (i : ℕ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  pos : 0 < i
  bound : i ≤ n
  sheet : Univalent.Sheet g
  injective : InjOn ((quad c)^[n-i]) (g '' Renorm.disk)
  over : (quad c)^[n-i] (g 0) = x
  mark : g v = c
  inside : ‖v‖ < 1
  away : δ*‖u‖^2 ≤ dist (g 0) c
  image : ∀ z ∈ g '' Renorm.disk, (quad c)^[n-i] z ∈ W
  omits : ∀ z ∈ g '' Renorm.disk, ∀ j < n-i, (quad c)^[j] z ≠ 0

public lemma Mark.analytic (h : Mark c x u n W δ i g v) : AnalyticOnNhd ℂ g Renorm.disk :=
  h.sheet.ana

@[expose] public def returns (c x : ℂ) (W : Set ℂ) (j : ℕ) :=
  (quad c)^[j] x ∈ W ∧ ∀ m < j, (quad c)^[m] x ≠ 0

@[expose] public def visits (c x : ℂ) (W : Set ℂ) (n : ℕ) :=
  (Finset.range n).filter fun j ↦ 0 < j ∧ returns c x W j

public lemma Mark.post (h : Mark c x u n W δ i g v) :
    critical (n-i) c ∈ W := by
  rw [critical_eq]
  exact h.image _ ⟨_,mem_ball_zero_iff.mpr h.inside,h.mark⟩

public lemma Mark.omit (h : Mark c x u n W δ i g v)
    (e : Mark c x u n W δ j f w) (a : i < j)
    (k : ¬returns c x W (j-i)) : f 0 ∉ g '' Renorm.disk := by
  intro t
  have l := h.image _ t
  rw [show n-i=(j-i)+(n-j) by have := e.bound; omega,iterate_add_apply,e.over] at l
  refine k ⟨l,?_⟩
  intro r q
  have M : r+(n-j) < n-i := by have := e.bound; omega
  have A := h.omits _ t _ M
  rwa [iterate_add_apply,e.over] at A

public lemma sparse_returns {I : Finset ℕ} (d : (visits c x W n).card ≤ N)
    (h : ∀ i ∈ I, 0 < i ∧ i ≤ n) : sparse (returns c x W) I N := by
  intro J g u
  let i := J.min' u
  let K := neighbors (returns c x W) J i
  have a (j) (w : j ∈ K) : i < j ∧ j ≤ n := by
    obtain ⟨m,b,_⟩ := Finset.mem_filter.mp w
    exact ⟨lt_of_le_of_ne (J.min'_le _ m) b,(h _ (g m)).2⟩
  let f (j : ℕ) := j-i
  have e : Set.InjOn f ↑K := by
    intro j m l r q
    have := a j m
    have := a l r
    unfold f at q
    omega
  refine ⟨i,J.min'_mem u,?_⟩
  apply le_trans _ d
  change K.card ≤ _
  rw [← Finset.card_image_of_injOn e]
  apply Finset.card_le_card
  intro t l
  obtain ⟨j,w,rfl⟩ := Finset.mem_image.mp l
  have k := a j w
  have i₀ := (h _ (g (J.min'_mem u))).1
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold f;omega),by unfold f;omega,?_⟩
  have v := (Finset.mem_filter.mp w).2.2
  rw [Nat.sub_eq_zero_of_le k.1.le,zero_add] at v
  exact v

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
