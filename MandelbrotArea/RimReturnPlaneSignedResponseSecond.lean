module

public import MandelbrotArea.RimReturnPlaneSignedResponsePeak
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
# The obstruction in terms of the second parameter derivative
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

namespace Tangent
open Coupling Concentration

namespace Signed
variable {d₀ t₀ K₂ r₀ P₁ Z₁ : ℝ} {b₅ b₆ : ℂ}

public lemma derivative_step (c : ℂ) (n : ℕ) :
    deriv (deriv (critical (n+1))) c =
      2*deriv (critical n) c^2+2*critical n c*deriv (deriv (critical n)) c := by
  have H : deriv (critical (n+1)) =
      fun a ↦ 2*critical n a*deriv (critical n) a+1 := funext fun a ↦ (Turning.recurrence a n).2
  have E := ((((critical_entire n c).hasDerivAt.const_mul 2).fun_mul
    ((critical_entire n).analyticAt c).deriv.differentiableAt.hasDerivAt).add_const 1).deriv
  rw [H,E]
  ring

/-- The signed moment is exactly a ratio of ordinary derivatives
of the orbit, with no varying parameter in the formula. -/
public theorem second (s : InfiniteReturns c) (n : ℕ) :
    deriv (deriv (critical n)) c = dyn c n*joint c n := by
  induction n with
  | zero =>
    have H : deriv (critical 0) = fun _ ↦ (1:ℂ) := funext fun a ↦ (hasDerivAt_id' a).deriv
    simp [H,joint]
  | succ n ih =>
    have L : dyn c (n+1)*(partialSum c (n+1)*velocity c n) =
        2*deriv (critical n) c^2 := by
      have D := s.nonzero n
      have Q := s.no_center n
      rw [partialSum,← ratio_up_to D,velocity,dyn_succ]
      field_simp
    rw [derivative_step,ih,joint_step,mul_add,L,dyn_succ]
    ring

public lemma second_ratio (s : InfiniteReturns c) (n : ℕ) :
    joint c n = deriv (deriv (critical n)) c / dyn c n := by
  rw [second s,mul_div_cancel_left₀ _ (s.nonzero n)]

public theorem large_second (b : 1 ≤ B) (t : 1 ≤ T) (h : 1 ≤ M) :
    ∃ η > (0:ℝ), ∀ {c : ℂ}, InfiniteReturns c → ¬Ample c →
      ∀ᶠ n in atTop, ∀ {k : ℕ}, n ≤ k → Shielded c k B →
        (‖dyn c (n+1)‖ ≤ T ∨ ‖critical n c‖ ≤ T*‖critical k c‖) →
        proximity c n*before c n ≤ M →
        proximity c n^2*moment c n ≤ M^2*‖critical k c‖^2 →
        ∃ i ≤ n, η*‖critical k c‖^2*‖dyn c i‖ <
          proximity c n^2*‖deriv (deriv (critical i)) c‖ := by
  obtain ⟨η,p,H⟩ := distance b t h
  refine ⟨η,p,?_⟩
  intro c s f
  filter_upwards [H s f] with n hn
  intro k I U Y D J
  obtain ⟨i,l,W⟩ := hn I U Y D J
  rw [second_ratio s,norm_div,← mul_div_assoc,lt_div_iff₀
    (norm_pos_iff.mpr (s.nonzero i))] at W
  exact ⟨i,l,W⟩
end Signed
end Tangent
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
