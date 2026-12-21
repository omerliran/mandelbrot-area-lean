module

public import MandelbrotArea.RimReturnPlaneOscillationSlope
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
# Uniform matching of the parameter derivatives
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
namespace Oscillation
open Turning
open Revisit Pivot Still

/-- The two parameter derivatives agree to arbitrary precision in
scaled coordinates throughout a quarter of the disk. -/
public theorem match_deriv (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (u : 1 ≤ L) (e : 0 < η) :
    ∃ d > (0:ℝ), ∀ {k i j : ℕ} {α ε R : ℝ}, Moving c k i j B T L α ε R d →
      ∀ a ∈ closedBall c (R/4),
        R*‖deriv (critical j) a-deriv (critical i) a‖ ≤ η*‖critical k c‖ := by
  have T₀ : 1 ≤ T+1 := by linarith only [t]
  have p : (0:ℝ) < 1/2 := by norm_num
  have v : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨M,d,m,x,H⟩ := Still.outer s f b T₀ u p v
  have Z := one_pos.trans_le T₀
  have y := add_pos m Z
  obtain ⟨γ,l,G⟩ := uniform_flat s f b T₀ v (show 0 < η/8/(M+(T+1)) by positivity)
  refine ⟨min 1 (min d γ),lt_min one_pos (lt_min x l),?_⟩
  intro k i j α ε R P a A
  have Y := left P (min_le_left ..)
  have D := relax P (min_le_right ..)
  have W := G P.shield P.first P.last Y
    (by rw [dist_comm];exact (relax D (min_le_right ..)).gap)
  have r := P.pos
  have V (z) (U : z ∈ ball c (R/2)) : ‖critical j z-critical i z‖ ≤ η/8*‖critical k c‖ := by
    have C : dist z c ≤ 1/2*proximity c k := by
      linarith only [mem_ball.mp U,P.center]
    have I := P.first.le.trans P.last
    have L₀ := H P.shield (relax D (min_le_left ..)).small I Y C
      ((mul_le_mul_of_nonneg_left ((mem_ball.mp U).le.trans (half_le_self r.le))
        (weights_pos c i).le).trans (budget P P.first.le))
    have F : ‖critical i z‖ ≤ (M+(T+1))*‖critical k c‖ := by
      linarith only [Y,L₀,norm_sub_norm_le (critical i z) (critical i c)]
    have U₀ := gap_clear c k z (mem_ball.mpr (C.trans_lt (mul_lt_of_lt_one_left
      (proximity_pos s.exceptional_mem.2 k) v))) i (Nat.lt_succ_of_le I)
    have K := W.2 z (mem_closedBall.mpr C)
    rw [dist_comm,dist_eq_norm,div_sub_one U₀,norm_div,div_lt_iff₀ (norm_pos_iff.mpr U₀)] at K
    apply K.le.trans
    apply (mul_le_mul_of_nonneg_left F (by positivity : 0 ≤ η/8/(M+(T+1)))).trans_eq
    rw [← mul_assoc,div_mul_cancel₀ _ y.ne']
  have J := Revisit.half_derivative (f:=fun z ↦ critical j z-critical i z) (half_pos r)
    (fun z _ ↦ ((critical_entire j).analyticAt z).sub ((critical_entire i).analyticAt z)) V
    (x:=a) (by rwa [show R/2/2 = R/4 by ring])
  rw [((critical_entire j a).hasDerivAt.fun_sub (critical_entire i a).hasDerivAt).deriv,
    le_div_iff₀ (half_pos r)] at J
  linarith only [J]
end Oscillation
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
