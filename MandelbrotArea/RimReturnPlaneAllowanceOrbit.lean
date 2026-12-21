module

public import MandelbrotArea.RimReturnPlaneAllowanceFlat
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
# Coverage from an expanding pair and a single large logarithmic derivative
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

namespace Intervals

variable {S₀ : ℕ → ℂ} {U₀ V₀ R₀ A₅ : ℕ → ℝ}
variable {I₂ I₃ : Finset (ℕ × ℕ)} {g₀ : ℕ × ℕ → ℝ}

namespace Allowance

variable {T₀ : ℕ → ℝ}

/-- Use only quantities along the critical orbit. The bound on
signed sums is needed only strictly before time k. -/
public theorem orbit_bound (s : InfiniteReturns c) (f : ¬Ample c)
    (b : 1 ≤ B) (t : 1 ≤ T) (p : 0 < η) (v : 1 < A) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k i j : ℕ} {K : ℝ}, Shielded c k B →
      Revisit c k i j T η δ → A*‖dyn c i‖ ≤ ‖dyn c j‖ →
      (∀ h < k, ‖partialSum c (h+1)‖ ≤ K) →
      ∀ n ≤ k, ∀ M : ℝ, 1 ≤ M → ‖critical n c‖ ≤ M*‖critical k c‖ →
        ‖critical k c‖^2*‖velocity c n‖ ≤ ε*(1+Real.log M)*
          (K+‖critical k c‖^2*speeds c k) := by
  obtain ⟨_,d,_,y,H⟩ := flat s f b t p v (half_pos e) 0
  refine ⟨d,y,?_⟩
  intro k i j K U J Q D n I M a w
  obtain ⟨h,P,_,_,_,F⟩ := H U J Q
  have H₀ : 1 ≤ K := by
    have O := D 0 (Nat.zero_lt_of_lt P)
    simpa [partialSum,dyn,orbit] using O
  have g := one_pos.trans_le H₀
  have u : 0 ≤ speeds c k := by unfold speeds;positivity
  have l : 0 < K+‖critical k c‖^2*speeds c k := by positivity
  have X : ‖critical k c‖^2*moment c k ≤ (K+‖critical k c‖^2*speeds c k)^2 := by
    linarith only [mul_le_mul_of_nonneg_left (bound_moment g.le D) (sq_nonneg ‖critical k c‖),
      sq_nonneg K,sq_nonneg (‖critical k c‖^2*speeds c k),
      show 0 ≤ K*‖critical k c‖^2*speeds c k by positivity]
  have R := zero_fit s l (le_add_of_nonneg_left g.le) X
  have N := anchor_control c (Y₀:=0) rfl l (n:=k) (by simpa [distance] using l.le)
  have Y : ‖Moment.point c k n‖ ≤ M := by
    rwa [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center k))]
  have B₀ := (D h P).trans ((le_add_of_nonneg_right
    (show 0 ≤ ‖critical k c‖^2*speeds c k by positivity)).trans
      (le_mul_of_one_le_left l.le (le_add_of_nonneg_right (Real.log_nonneg a))))
  linarith only [F R N n I M a Y,mul_le_mul_of_nonneg_left B₀ e.le]

/-- A visit whose magnitude is a fixed fraction of the displayed
orbit quantity suffices along arbitrarily close expanding pairs. -/
public theorem coverage (s : InfiniteReturns c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < η) (v : 1 < A) (e : 0 < ε)
    (h : ∀ δ : ℝ, 0 < δ → ∃ k i j n : ℕ, ∃ K M : ℝ, Shielded c k B ∧
      Revisit c k i j T η δ ∧ A*‖dyn c i‖ ≤ ‖dyn c j‖ ∧
      (∀ l < k, ‖partialSum c (l+1)‖ ≤ K) ∧ n ≤ k ∧ 1 ≤ M ∧
      ‖critical n c‖ ≤ M*‖critical k c‖ ∧
      ε*(1+Real.log M)*(K+‖critical k c‖^2*speeds c k) <
        ‖critical k c‖^2*‖velocity c n‖) : Ample c := by
  by_contra f
  obtain ⟨d,y,G⟩ := orbit_bound s f b t p v e
  obtain ⟨k,i,j,n,K,M,U,J,Q,D,I,a,w,C⟩ := h d y
  exact C.not_ge (G U J Q D n I M a w)
end Allowance
end Intervals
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
