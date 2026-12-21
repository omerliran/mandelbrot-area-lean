module

public import MandelbrotArea.RimReturnPlaneConcentrationLater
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
# A close pair matches the full subsequent velocity sequence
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

namespace Concentration
open Coupling

/-- At a bounded return with a derivative floor, an earlier
neighbor matches all later logarithmic velocities. -/
public theorem shadow (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ B)
    (t : 1 ≤ T) (g : 0 < η) (v : 0 < θ) (e : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k i j : ℕ} {K : ℝ}, Shielded c k B →
      Control c k K θ → i ≤ j → j ≤ k → η ≤ ‖dyn c (j+1)‖ →
      ‖Moment.point c k j‖ ≤ T → dist (Moment.point c k i) (Moment.point c k j) ≤ δ →
      ∀ h : ℕ, h+j ≤ k → ‖velocity c (h+i)-velocity c (h+j)‖ ≤ ε*K := by
  obtain ⟨A,a,H⟩ := FlightWindow.source b
  have u := one_pos.trans_le a
  have r := one_pos.trans_le t
  let ν := min (1/12288) (ε/(208*A))
  have p : 0 < ν := by unfold ν;positivity
  have w : 12288*ν ≤ 1 := by linarith only [show ν ≤ 1/12288 from min_le_left ..]
  have V : ν*(208*A) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  obtain ⟨d,y,F⟩ := base s f b (show 1 ≤ T+1 by linarith only [t]) v (mul_pos p g)
  obtain ⟨m,z,G⟩ := local_velocity s f b t v e
  refine ⟨min m (min 1 (min d (ν*η/(16*T*A)))),by positivity,?_⟩
  intro k i j K U D I J E Y Q h N
  cases h with
  | zero =>
    rw [zero_add,zero_add]
    exact G U D (I.trans J) J Y (Q.trans (min_le_left ..))
  | succ h =>
    have Ω := H s U (norm_nonneg _)
    have X := post_size (mem_visits.mpr ⟨I,Q.trans (min_le_right ..)⟩) Y (min_le_left ..)
    have Y₀ := Y.trans (show T ≤ T+1 by linarith)
    rw [Moment.point,norm_div,div_le_iff₀ Ω.pos] at X Y₀
    have W := (Q.trans (min_le_right ..)).trans (min_le_right ..)
    rw [Moment.point,Moment.point,scale_dist] at W
    obtain ⟨x,P,M⟩ := Duo.lift_point t a p (by linarith only [w,p]) Ω J E Y
      (W.trans (min_le_right ..))
    have L : (quad c)^[j+1] x = critical (i+1) c := by
      rw [iterate_succ_apply',M]
      rfl
    have B₀ := sq_pos_of_pos Ω.pos
    have Z := F U (mul_pos B₀ D.pos) (mul_le_mul_of_nonneg_left D.total B₀.le)
      (by linarith only [mul_le_mul_of_nonneg_left D.radius B₀.le]) I J X Y₀
      ((div_le_iff₀ Ω.pos).mp (W.trans (min_le_left ..)))
    rw [show h+1+i=h+(i+1) by omega,show h+1+j=h+(j+1) by omega]
    apply le_trans (later Ω a p w P L (by omega) D ?_)
    · linarith only [mul_le_mul_of_nonneg_right V D.pos.le]
    linarith only [Z,mul_le_mul_of_nonneg_right E (mul_pos (mul_pos p B₀) D.pos).le]
end Concentration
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
