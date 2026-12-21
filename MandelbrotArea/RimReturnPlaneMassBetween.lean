module

public import MandelbrotArea.RimReturnPlaneMassOscillation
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.AbsMax

/-!
# Testing weights strictly between two visits suffices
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
namespace Flatness
open Bridge ExpansionGap Delivery
variable {σ₀ J₁ I₀ : ι → ℕ}

variable {β₀ : ℕ → ℂ} {Y₁ X₁ : ℝ} {l₁ l₂ : ℕ}

open Rescaling Rescaling.Span Schottky Punctures.Contacts

namespace Mass
open RootFloor ReturnJet.Reciprocal.Translation
variable {H₁ C₀ T₁ K₁ : ℝ}

open Revisit.Separator.WeakReturn
variable {q h l : ℕ}

/-- A large partial sum after the first visit forces a gap at
every tested strong visit, whether before or after the pair. -/
public theorem gap_after (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (m : 1 ≤ M) (q : 0 < θ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B → Revisit c k i j T η δ →
      ∀ l : ℕ, i ≤ l → l ≤ k → ε*weights c k < ‖partialSum c (l+1)‖ →
      ∀ n ≤ k, ‖critical n c‖ ≤ M*‖critical k c‖ → θ ≤ ‖dyn c (n+1)‖ →
        (ε/2)*weights c k < |weights c l-weights c n| := by
  obtain ⟨α,r,F⟩ := peak_growth s f b t p e
  obtain ⟨a,u,G⟩ := silent s f b t p (show 1 < 1+α by linarith) m q e
  refine ⟨_,lt_min r u,?_⟩
  intro k i j U V l L N X
  have Z := F U (V.relax (min_le_left ..)) l L N X.le
  exact G U (V.relax (min_le_right ..)) Z l N X

/-- To bound all the partial sums from i to n it suffices to
cover the open interval between i and j in mass coordinates.
Only points through n need be covered. -/
public theorem between (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (m : 1 ≤ M) (q : 0 < θ) (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j n : ℕ}, Shielded c k B → Revisit c k i j T η δ →
      n ≤ k →
      (∀ l : ℕ, i < l → l < j → l ≤ n →
        ∃ a ≤ k, ‖critical a c‖ ≤ M*‖critical k c‖ ∧ θ ≤ ‖dyn c (a+1)‖ ∧
          |weights c l-weights c a| ≤ (ε/2)*weights c k) →
        ∀ l : ℕ, i ≤ l → l ≤ n → ‖partialSum c (l+1)‖ ≤ ε*weights c k := by
  obtain ⟨a,r,F⟩ := gap_after s f b t p m q e
  obtain ⟨d,o,G⟩ := before_pair s f b t p e
  obtain ⟨w,y,H⟩ := endpoints s f b t p e
  refine ⟨_,lt_min r (lt_min o y),?_⟩
  intro k i j n U V N Z l g h
  obtain ⟨L,P⟩ := choose_peak c (g.trans h)
  apply le_trans (P.2.2 l g h)
  by_contra! X
  have R := G U (V.relax ((min_le_right ..).trans (min_le_left ..))) le_rfl N P X.le
  have D : i < L := P.1.lt_of_ne (fun Y ↦ by
    subst L
    exact X.not_ge (H U (V.relax ((min_le_right ..).trans (min_le_right ..)))).1)
  obtain ⟨u,L₀,J,K,D₀⟩ := Z L D R P.2.1
  exact D₀.not_gt (F U (V.relax (min_le_left ..)) L P.1 (P.2.1.trans N) X u L₀ J K)

end Mass

end Flatness
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
