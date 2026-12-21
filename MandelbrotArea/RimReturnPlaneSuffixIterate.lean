module

public import MandelbrotArea.RimReturnPlaneSuffixTrace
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

import Mathlib.Analysis.Complex.Liouville
/-!
# One error charge per perturbation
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

namespace Clear
namespace Response
open Clear.Oscillation
open Turning
open Revisit Pivot Still

variable {γ : ℝ}
variable {A₀ : Finset ℂ} {I₁ : Finset ℕ}

variable {Z Y₀ : ℕ → ℂ}

namespace Suffix
open Gap.ContactsAtScale
variable {β τ₀ : ℝ} {y₀ : ℂ} {G₁ : ℂ → ℂ}
variable {Z₁ X₁ : ℕ → ℂ} {U₀ : ℕ → ℝ}

/-- All future projections have the same leading term. Thus the
per-step loss is proportional to the increment, even if the
individual projection has large curvature in the original units. -/
public theorem project (s : InfiniteReturns c) (p : 0 < R) (e : 0 < ε) (v : ε ≤ 1)
    (W : Wide c k j (4096*R/ε)) (T : Trace c j h Z₁ X₁ U₀ R ε)
    (l : j ≤ i) (q : i ≤ h) (m : i ≤ n) (u : n ≤ k) :
    ‖forecast c n i (Z₁ i)-X₁ i‖ ≤ ε*U₀ i := by
  induction i, l using Nat.le_induction generalizing n with
  | base => exact forecast_start s p e v W T q m u
  | succ i l ih =>
    have a := Nat.le_trans (Nat.le_succ i) q
    have b := T.height i l a
    have r := T.height (i+1) (Nat.le_succ_of_le l) q
    have y := T.step i l q
    have z := T.debit i l q
    have V : ‖X₁ (i+1)-X₁ i‖ ≤ 2*R := by linarith only [norm_sub_le (X₁ (i+1)) (X₁ i),b,r]
    have g : dist (quad c (Z₁ i)) (critical (i+1) c) ≤ 2*R*‖dyn c (i+1)‖ := by
      apply forecast_size s b (T.cost i l a)
      rw [forecast_one c (Nat.lt_succ_self i)]
      exact ih a (Nat.le_succ i) (m.trans u)
    have h₀ := mul_pos p (norm_pos_iff.mpr (s.nonzero (i+1)))
    have L : dist (Z₁ (i+1)) (quad c (Z₁ i)) ≤ 2*R*‖dyn c (i+1)‖ := by
      rw [y,dist_eq_norm,add_sub_cancel_left,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right V (norm_nonneg _)
    have E := normalized s p e v W (Nat.le_succ_of_le l) m u (x:=quad c (Z₁ i))
      (by linarith only [g,h₀]) (y:=Z₁ (i+1)) (by
        linarith only [dist_triangle (Z₁ (i+1)) (quad c (Z₁ i)) (critical (i+1) c),g,L,h₀])
    have J : (Z₁ (i+1)-quad c (Z₁ i))/dyn c (i+1) = X₁ (i+1)-X₁ i := by
      rw [y,add_sub_cancel_left,mul_div_cancel_left₀ _ (s.nonzero _)]
    rw [J,forecast_one c m] at E
    have N := ih a ((Nat.le_succ i).trans m) u
    have O := norm_add_le (forecast c n (i+1) (Z₁ (i+1))-forecast c n i (Z₁ i)-
      (X₁ (i+1)-X₁ i)) (forecast c n i (Z₁ i)-X₁ i)
    rw [show ∀ x y z w : ℂ, x-y-(z-w)+(y-w)=x-z by intros;ring] at O
    linarith only [E,O,N,mul_le_mul_of_nonneg_left z e.le]
end Suffix
end Response
end Clear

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
