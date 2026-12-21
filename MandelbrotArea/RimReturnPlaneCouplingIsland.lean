module

public import MandelbrotArea.RimReturnPlaneCouplingThin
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
# Velocity peaks force isolation on the whole earlier strong orbit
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

namespace Coupling

/-- A velocity measured against the maximum signed sum and the
total motion. The position may be in any prescribed band. -/
public structure Peak (c : ℂ) (k l : ℕ) (M K ε : ℝ) : Prop where
  time : l ≤ k
  radius : 1 ≤ M
  position : ‖critical l c‖ ≤ M*‖critical k c‖
  speed : ε*(1+Real.log M)*K ≤ ‖critical k c‖^2*‖velocity c l‖

public lemma peak_speed (h : Peak c k l M K ε) (e : 0 < ε) (D : Bound c k K) :
    ε*K ≤ ‖critical k c‖^2*‖velocity c l‖ := by
  have z := positive D
  have p := Real.log_nonneg h.radius
  linarith only [h.speed,show 0 ≤ ε*Real.log M*K by positivity]

public lemma strong (s : InfiniteReturns c) (b : 1 ≤ B)
    (U : Shielded c k B) (D : Bound c k K) (h : Peak c k l M K ε) (e : 0 < ε) :
    2*ε/(B*scaleCost)^2 ≤ ‖dyn c (l+1)‖ := by
  have p := one_pos.trans_le Span.scale_one
  have o := one_pos.trans_le b
  have Z := pow_le_pow_left₀ (norm_nonneg _) (Pivot.floor s b U h.time) 2
  rw [mul_pow] at Z
  have G := mul_le_mul_of_nonneg_left (D.sums l h.time) (norm_nonneg (dyn c (l+1)))
  rw [← reaction_square s] at G
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (positive D)
  linarith only [peak_speed h e D,mul_le_mul_of_nonneg_right Z (norm_nonneg (velocity c l)),
    mul_le_mul_of_nonneg_left G (sq_nonneg (B*scaleCost))]

/-- Every strong visit at or before a peak has an isolated
position among *all* the visits, including later weak ones. -/
public theorem isolation (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (p : 0 < η) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k l i j : ℕ} {K M : ℝ}, Shielded c k B → Bound c k K →
      Peak c k l M K ε → i ≤ l → η ≤ ‖dyn c (i+1)‖ → ‖Moment.point c k i‖ ≤ T →
      j ≤ k → j ≠ i → δ < dist (Moment.point c k j) (Moment.point c k i) := by
  obtain ⟨C,q,H⟩ := speed_peak b
  obtain ⟨R,θ,N,u,v,G⟩ := count s f b t p (div_pos e q)
  obtain ⟨d,y,F⟩ := thin s f b (show 1 ≤ T+1 by linarith only [t]) (lt_min p v) e
  refine ⟨min R (min d 1),by positivity,?_⟩
  intro k l i j K M U D Q I E X J Y
  by_contra! Z
  obtain ⟨Z₀,Z₁⟩ := le_min_iff.mp Z
  have W : ε/C*K ≤ ‖partialSum c (l+1)‖ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ q,mul_comm _ C]
    exact (peak_speed Q e D).trans (H s U Q.time)
  have a := I.trans Q.time
  have m := mem_visits.mpr ⟨J,Z₀⟩
  have w := (G U D a E X ⟨l,I,Q.time,W⟩).2 j m
  have B₀ : ‖Moment.point c k j‖ ≤ T+1 :=
    post_size (mem_visits.mpr ⟨J,Z₁⟩) X (min_le_right ..)
  have A₀ := X.trans (show T ≤ T+1 by linarith)
  have D₀ := Z₁.trans (min_le_left ..)
  rcases lt_or_gt_of_ne Y with r|r
  · have V : Revisit c k j i (T+1) (min η θ) d :=
      ⟨r,a,(min_le_right ..).trans w,B₀,A₀,by rw [dist_comm];exact D₀⟩
    exact Q.speed.not_gt (F U D V l (r.le.trans I) Q.time M Q.radius Q.position)
  have V : Revisit c k i j (T+1) (min η θ) d :=
    ⟨r,J,(min_le_left ..).trans E,A₀,B₀,D₀⟩
  exact Q.speed.not_gt (F U D V l I Q.time M Q.radius Q.position)
end Coupling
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
