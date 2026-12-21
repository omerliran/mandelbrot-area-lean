module

public import MandelbrotArea.RimReturnPlaneAllowanceScale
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
# Distance to centers with a separate allowance for each endpoint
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

/-- Uniform control of the rescaled trial cost. -/
public lemma fits_price (h : Fits c k n 1 T₀)
    (G : Controls c n K T₀) (q : 0 ≤ R) (p : 0 < η)
    (l : 24*η ≤ 1) (y : R*K ≤ η*‖critical k c‖^2) :
    let X := η*‖critical k c‖^2
    let T := fun i ↦ X*T₀ i
    price c R T n ≤ 24*X*Real.exp 1 ∧ ∀ i ≤ n, ratio c T i ≤ 1/4 := by
  intro X T
  have o : 0 ≤ X := by unfold X;positivity
  have v (i) : 0 ≤ T i := mul_nonneg o (h.pos i)
  have t : amount c T (n+1) ≤ η := by
    unfold T X
    rw [amount_scale]
    linarith only [mul_le_mul_of_nonneg_left h.first p.le]
  have u : chargeSum c T n ≤ X := by
    unfold T X
    rw [charge_scale]
    have F : η*‖critical k c‖^2*chargeSum c T₀ n ≤ 1 := by
      linarith only [l,mul_le_mul_of_nonneg_left h.second p.le]
    linarith only [mul_le_mul_of_nonneg_left F (mul_nonneg p.le (sq_nonneg ‖critical k c‖))]
  have A := (amount_mono c v (Nat.le_succ n)).trans t
  constructor
  · apply mul_le_mul _ (Real.exp_le_exp.mpr (show 24*amount c T n ≤ 1 by
      linarith only [A,l])) (Real.exp_pos _).le (by positivity)
    have W : variation (difference c R T) (n+1) ≤ X :=
      variation_scale h.pos G q y
    linarith only [W,u]
  intro i I
  exact ((ratio_le c v I).trans t).trans (by linarith only [l])

/-- Quantitative distance to the nearest center through period n+1.
No restriction on the number of summands or smallness of the
shielded return. The constant is independent of the selected radii. -/
public theorem disk (b : 1 ≤ B) :
    ∃ η > (0:ℝ), ∀ {c : ℂ} {k n : ℕ} {T : ℕ → ℝ} {K : ℝ},
      InfiniteReturns c → Shielded c k B → n ≤ k → Fits c k n 1 T →
      Controls c n K T → η*‖critical k c‖^2 < K*proximity c n := by
  obtain ⟨θ,v,H⟩ := exclusion b
  let η := min (1/24) (θ/(24*Real.exp 1))
  have h : 0 < η := by unfold η; positivity
  have i : 24*η ≤ 1 := by linarith only [show η ≤ 1/24 from min_le_left ..]
  have j : η*(24*Real.exp 1) ≤ θ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨η,h,?_⟩
  intro c k n T K s U I A G
  by_contra! Y
  rw [mul_comm K] at Y
  have q := (proximity_pos s.exceptional_mem.2 n).le
  obtain ⟨D,P⟩ := fits_price A G q h i Y
  apply (lt_irrefl (proximity c n))
  apply H s U I (fun l ↦ mul_nonneg (by positivity) (A.pos l)) P
  linarith only [D,mul_le_mul_of_nonneg_right j (sq_nonneg ‖critical k c‖)]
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
