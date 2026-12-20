module

public import MandelbrotArea.RimReturnPlaneSeparatorFirstDisk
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
# The first univalent branch before any comparable visit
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
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

/-- If no comparable visit occurs during the initial segment, then
all roots in a fixed larger disk fall into a single cluster. -/
public theorem early_cluster (b : 1 ≤ B) (a : 1 ≤ C) (e : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h ≤ k →
      (∀ i < h, A*‖critical k c‖ < ‖critical i c‖) →
      ∀ {i j : ℕ} {x y : ℂ}, i < h → j < h →
        (quad c)^[i] x = 0 → (quad c)^[j] y = 0 →
        dist x c ≤ C*‖critical k c‖^2 → dist y c ≤ C*‖critical k c‖^2 →
        dist x y < ε*‖critical k c‖^2 := by
  obtain ⟨T,t,H⟩ := ProjectionRate.collapse b a e
  obtain ⟨A,_,v,_,J⟩ := spacing b t
  refine ⟨A,v,?_⟩
  intro c k h s F p G
  apply H s.exceptional_mem.2 F p
  intro i l m
  by_contra! g
  obtain ⟨j,V,W,_⟩ := J s F l le_rfl g (le_mul_of_one_le_left (norm_nonneg _) t)
  exact (G j (V.trans_le m)).not_ge W

/-- A first visit or a univalent branch with an isolated zero.
This alternative does not use failure of coverage. -/
public theorem early_branch (b : 1 ≤ B) (a : 1 ≤ C) (t : 32 ≤ T) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c : ℂ} {k h : ℕ}, InfiniteReturns c →
      Shielded c k B → h ≤ k →
      (∀ i < h, A*‖critical k c‖ < ‖critical i c‖) →
      (∃ i < h, ∃ z, (quad c)^[i] z = 0 ∧ dist z c ≤ C*‖critical k c‖^2) →
      ∃ i < h, Rescaling.Branch c h i T (T*(2*C*‖critical k c‖^2)) := by
  obtain ⟨U,u,H⟩ := first_disk a t
  obtain ⟨A,v,G⟩ := early_cluster b (a.trans u) one_pos
  refine ⟨A,v,?_⟩
  intro c k h s F p D X
  refine H (sq_pos_of_pos (norm_pos_iff.mpr (s.no_center k))) X ?_
  intro i j x y o z V W J K
  simpa only [one_mul] using G s F p D o z V W J K

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
