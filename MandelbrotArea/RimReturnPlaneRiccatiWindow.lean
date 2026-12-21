module

public import MandelbrotArea.RimReturnPlaneRiccatiEnergy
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
# Control at a freely chosen source scale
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

namespace Riccati
open scoped ComplexConjugate
variable {b' g' u' v' y' p' s' q' z' : ℂ} {μ₀ : ℝ}
variable {d' a' v₁ : ℂ}
variable {X₅ Z₅ G₅ : ℕ → ℂ}

/-- Quantitative hypotheses using only one orbit.
The square sum for parameter velocities omits the terminal point. -/
public structure Window (c : ℂ) (n : ℕ) (R L M θ : ℝ) : Prop where
  source : 0 < R
  radius : 0 ≤ L
  weight : L*weights c n ≤ M*R
  bend : ∀ i ≤ n, R*‖QuadTransfer.bend c i‖ ≤ M
  spatial : R^2*Riccati.spatial c (n+1) ≤ M^2
  temporal : L^2*Riccati.temporal c n ≤ θ
  signed : ∀ i ≤ n, L^2*‖joint c i‖ ≤ θ*R

public lemma scaled (h : Window c n R L M θ) (p : dist a c ≤ L) (I : i ≤ n) :
    dist a c/R*weights c i ≤ M := by
  rw [div_mul_eq_mul_div,div_le_iff₀ h.source]
  exact (mul_le_mul p (weights_mono _ I) (weights_pos _ _).le h.radius).trans h.weight

public theorem stable (s : InfiniteReturns c) (m : 1 ≤ M) (t : 0 < θ)
    (h : Window c n R L M θ) (p : dist a c ≤ L) :
    Stable (input c a R) (coefficient c R) (M+M^2) θ n := by
  have r := h.source
  have u := one_pos.trans_le m
  have d := pow_le_pow_left₀ dist_nonneg p 2
  have f : M ≤ M+M^2 := le_add_of_nonneg_right (sq_nonneg M)
  refine ⟨fun i I ↦ ((input_bound c a r i).trans (scaled h p I)).trans f,?_,?_,?_,?_⟩
  · intro i I
    rw [drift_eq,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos r,Complex.norm_two]
    exact le_trans (by linarith only [h.bend i I,u]) f
  · rw [volume_eq,variation_eq _ _ r,energy_eq _ r]
    apply add_le_add
    · linarith only [scaled h p le_rfl,show 0 ≤ dist a c/R by positivity]
    have b : spatial c n ≤ spatial c (n+1) := by
      rw [spatial,spatial,Finset.sum_range_succ]
      exact le_add_of_nonneg_right (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg R),h.spatial,sq_nonneg M]
  · rw [velocity_eq s r]
    have b : 0 ≤ temporal c n := by unfold temporal;positivity
    linarith only [mul_le_mul_of_nonneg_right d b,h.temporal,t]
  intro i I
  rw [force_eq s r,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r,
    div_le_iff₀ r,shift,norm_div,Complex.norm_two,norm_mul,norm_pow,← dist_eq_norm]
  linarith only [mul_le_mul_of_nonneg_right d (norm_nonneg (joint c i)),
    h.signed i I,mul_pos t r]
end Riccati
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
