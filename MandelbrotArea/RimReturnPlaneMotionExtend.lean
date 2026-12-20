module

public import MandelbrotArea.RimReturnPlaneMotionIterate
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
# A fixed fraction of a disk stays center free past a strong revisit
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
namespace Duo
namespace Revisit

open Rescaling Rescaling.Span Schottky
variable {D H : ℝ} {Y Z : ℂ → ℂ}
/-- Parameter version of the dynamical lag theorem. The new radius
is a fixed fraction of any input radius free of earlier centers.
No velocity assumption or frequency test is used. -/
public theorem parameter_lags (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) (m : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ {c : ℂ} {k i j : ℕ} {ε R : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε → ε ≤ d → 0 < R →
      Schottky.clear c R (k+1) → Schottky.clear c (d*R) (k+m*(j-i)+1) := by
  obtain ⟨A,h,F⟩ := FlightWindow.source b₀
  obtain ⟨L,l,U⟩ := ratio_shift b₀ t
  obtain ⟨δ,p,V⟩ := preserve_many b₀ t e m (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have H := one_pos.trans_le h
  let d := min (1/2) (δ/(L+A))
  have P : 0 < d := by unfold d; positivity
  have W : d ≤ 1/2 := min_le_left ..
  have D : (L+A)*d ≤ δ := (le_div_iff₀' (add_pos l H)).mp (min_le_right ..)
  have M : d ≤ δ := by
    linarith only [D,mul_pos l P,mul_le_mul_of_nonneg_right h P.le]
  refine ⟨d/2,half_pos P,by linarith only [W],?_⟩
  intro c k i j ε R s w z v r C
  have q : ε ≤ d := by linarith only [v,P]
  have S := F s w (norm_nonneg _)
  rw [show d/2*R = 1/2*(d*R) by ring]
  have J : d*R ≤ R/2 := by linarith only [mul_le_mul_of_nonneg_right W r.le]
  apply V s w z (q.trans M) (mul_pos P r)
    (fun a A ↦ C a (ball_subset_ball (by linarith only [J,r] : d*R ≤ R) A))
  intro a X
  have N := (mem_ball.mp X).le
  have B₁ := U s w (z.first.le.trans z.last) z.last z.next r C (N.trans J)
  have Q := B₁.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ r).mpr N) l.le)
  apply (dist_triangle _ (critical j c / critical i c) _).trans
  linarith only [Q,ratio_base S z,mul_le_mul_of_nonneg_left q H.le,D]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
