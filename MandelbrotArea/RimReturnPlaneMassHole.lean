module

public import MandelbrotArea.RimReturnPlaneMassDelay
public import MandelbrotArea.RimReturnPlaneMassSilent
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
# All nearby centers are preceded by an interval missing strong visits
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

/-- The constants controlling the missing interval and the initial
fraction of the orbit in mass coordinates are fixed before the
position and derivative cutoffs. The same record works for every
center in the indicated parameter disk. -/
public theorem hole (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (v : 0 < L) :
    ∃ ε C : ℝ, 0 < ε ∧ 1 ≤ C ∧ ∀ {T η A M θ : ℝ},
      1 ≤ T → 0 < η → 1 < A → 1 ≤ M → 0 < θ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ {k i j : ℕ}, Shielded c k B →
        Revisit c k i j T η δ → A*‖dyn c i‖ ≤ ‖dyn c j‖ →
        ∃ h ≤ k, ‖critical h c‖ ≤ 2*C*‖critical k c‖ ∧
          (∀ m < h, C*‖critical k c‖ < ‖critical m c‖) ∧
          ∀ {a : ℂ} {n : ℕ}, n ≤ k → critical n a = 0 →
            weights c k*dist c a ≤ L*‖critical k c‖^2 →
            ∃ l : ℕ, h < l ∧ l ≤ n ∧ weights c h+ε*weights c k < weights c l ∧
              ε*weights c k < ‖partialSum c (l+1)‖ ∧
              ∀ m ≤ k, ‖critical m c‖ ≤ M*‖critical k c‖ → θ ≤ ‖dyn c (m+1)‖ →
                ε*weights c k < |weights c l-weights c m| := by
  obtain ⟨ε,C,p,t,H⟩ := delay b v
  obtain ⟨d,y,G⟩ := first_entry b t
  have z : 1 ≤ 2*C := by linarith only [t]
  obtain ⟨β,u,D⟩ := entry_floor b z y
  refine ⟨ε/2,C,half_pos p,t,?_⟩
  intro T η A M θ t₁ o a m q
  obtain ⟨δ,r,F⟩ := silent s f b t₁ o a (m.trans (le_max_left M (2*C))) (lt_min q u) p
  refine ⟨δ,r,?_⟩
  intro k i j U V W
  obtain ⟨h,l,X,Y,Z⟩ := G s U
  refine ⟨h,l,X,Y,?_⟩
  intro x n w e P
  obtain ⟨g,I,J,N⟩ := H s U l w e P Y
  have Q := F U V W g (J.trans (max_le l w)) N
  have R := norm_nonneg (critical k c)
  have E := Q h l (X.trans (mul_le_mul_of_nonneg_right (le_max_right ..) R))
    ((min_le_right ..).trans (D s U l X Z))
  rw [abs_of_nonneg (sub_nonneg.mpr (weights_mono c I))] at E
  have r₀ := mul_pos (half_pos p) (weights_pos c k)
  have B₀ : h < g := lt_of_not_ge (fun g₀ ↦ by linarith only [E,r₀,weights_mono c g₀])
  refine ⟨g,B₀,by omega,by linarith only [E],by linarith only [r₀,N],?_⟩
  intro m L Y₀ Z₀
  exact Q m L (Y₀.trans (mul_le_mul_of_nonneg_right (le_max_left ..) R))
    ((min_le_left ..).trans Z₀)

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
