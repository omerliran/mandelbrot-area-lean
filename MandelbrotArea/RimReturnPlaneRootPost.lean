module

public import MandelbrotArea.RimReturnPlaneRootSpacing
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

/-!
# The cost of precritical encounters after a strong collision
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
namespace Bridge
variable {τ₂ μ₀ τ₀ d₁ d₂ : ℝ} {χ : ℂ → ℂ} {I : Finset ℕ}
open Rescaling.Span
namespace Twin

/-- The proximity of a pair of critical values forces large
expansion at every later precritical encounter in the excursion.
The comparison time may belong to the appended part. -/
public theorem post_spacing :
    ∃ d : ℝ, 0 < d ∧ ∀ {c x : ℂ} {j n : ℕ} {R : ℝ},
      NoShort c (j+n) → 0 < R → 0 < j →
      (quad c)^[j] x = 0 → Backward.Clear c x j R →
      (∀ l < n, R ≤ ‖critical l c‖) →
      4*‖mulAt c x j‖*dist (critical n c) x < d*R →
      ∀ i < j+n, ∀ m ≤ j+n, i ≠ m →
        d*R*‖dyn c i‖ ≤ 8*‖mulAt c x j‖*‖dyn c n‖*dist (critical m c) (critical i c) := by
  obtain ⟨d,p,_,F⟩ := append
  refine ⟨d,p,?_⟩
  intro c x j n R s q m E a b w i l k h v
  rw [critical_eq] at w
  obtain ⟨Y,H⟩ := F s q m E a (fun a t ↦ by rw [← critical_eq]; exact b a t) w
  have S := Y.spacing l h v
  rw [← critical_eq,← critical_eq] at S
  change d*R*‖dyn c i‖ ≤ 4*‖dyn c (j+n)‖*dist (critical k c) (critical i c) at S
  change ‖dyn c (j+n)‖ ≤ 2*‖mulAt c x j‖*‖dyn c n‖ at H
  linarith only [S,mul_le_mul_of_nonneg_right H (dist_nonneg (x:=critical k c) (y:=critical i c))]

/-- Even an unbounded number of intervening steps cannot offset a
close strong pair when the product of the two costs is bounded. -/
public theorem cost_at_collision (t : 0 < T) (a : 0 < η) (b : 0 < K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {c x : ℂ} {j n i m : ℕ} {R : ℝ},
      NoShort c (j+n) → 0 < R → 0 < j → (quad c)^[j] x = 0 →
      Backward.Clear c x j R → (∀ l < n, R ≤ ‖critical l c‖) →
      i < j+n → m ≤ j+n → i ≠ m → ‖critical i c‖ ≤ T*R → η ≤ ‖dyn c (i+1)‖ →
      dist (critical m c) (critical i c) ≤ δ*R → ‖mulAt c x j‖*‖dyn c n‖*R ≤ K →
      δ*R ≤ ‖mulAt c x j‖*dist (critical n c) x := by
  obtain ⟨d,p,F⟩ := post_spacing
  let δ := min (d/4) (d*η/(32*T*K))
  have q : 0 < δ := lt_min (by positivity) (by positivity)
  have u : 4*δ ≤ d := by linarith only [show δ ≤ d/4 from min_le_left ..]
  have V : δ*(32*T*K) ≤ d*η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨δ,q,?_⟩
  intro c x j n i m R s r l w A H g Y h e E P C
  by_contra! U
  have L := F s r l w A H (by linarith only [U,mul_le_mul_of_nonneg_right u r.le]) i g m Y h
  rw [Rescaling.critical_step] at E
  have W : η ≤ 2*T*R*‖dyn c i‖ := by
    linarith only [E,mul_le_mul_of_nonneg_right e (norm_nonneg (dyn c i))]
  have X : d*η ≤ 16*T*K*δ := by
    linarith only [mul_le_mul_of_nonneg_left W p.le,
      mul_le_mul_of_nonneg_left L t.le,
      mul_le_mul_of_nonneg_left P (show 0 ≤ T*‖mulAt c x j‖*‖dyn c n‖ by positivity),
      mul_le_mul_of_nonneg_right C (mul_pos t q).le]
  linarith only [X,V,mul_pos p a]
end Twin
end Bridge

end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
