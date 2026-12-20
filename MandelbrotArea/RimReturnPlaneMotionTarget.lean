module

public import MandelbrotArea.RimReturnPlaneMotionWindow
public import MandelbrotArea.RimReturnPlaneDuoForced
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
# A bounded-depth precritical target for arbitrarily many extra lags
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

/-- One fixed multiple of the lag supplies an omitted value at the
scale of the first visit. The multiple can be chosen before the
number of repetitions we later want to study. -/
public theorem target (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η) :
    ∃ d : ℝ, ∃ N : ℕ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → ε ≤ d →
      ∃ h, 0 < h ∧ h ≤ N*(j-i) ∧ ∃ z, (quad c)^[h] z = 0 ∧
        2*dist z (critical i c) ≤ ‖critical i c‖ := by
  obtain ⟨A,a,G⟩ := FlightWindow.source b₀
  obtain ⟨δ,N,p,H⟩ := forced_depth b₀ t e (le_max_left B (16*A))
  obtain ⟨d,M,q,F⟩ := fixed_spacing b₀ t e
  refine ⟨min δ d,M+N,lt_min p q,?_⟩
  intro c k i j ε s w z u v
  have J := F s w z u (v.trans (min_le_right ..))
  obtain ⟨n,l,m,x,X,Y⟩ := H s w z u (v.trans (min_le_left ..))
  have E := z.first.le.trans z.last
  refine ⟨n-i,by omega,by rw [Nat.add_mul];omega,(quad c)^[i] x,?_,?_⟩
  · rw [← iterate_add_apply,Nat.sub_add_cancel (E.trans l.le),X]
  have O := G s w (norm_nonneg _)
  let r := ‖critical k c‖^2/A
  have R : 0 < r := O.clear.pos
  have L : 16*dist x c < r := by
    rw [show r = ‖critical k c‖^2/A from rfl,lt_div_iff₀ (one_pos.trans_le a)]
    linarith only [Y,mul_le_mul_of_nonneg_right (le_max_right B (16*A)) (dist_nonneg (x:=x) (y:=c))]
  have T₀ : 8*dist x c < r := by linarith only [L,R]
  have W := (physical_growth ((iterate_entire c i).mono (subset_univ _)) (O.injective E) T₀).1
  rw [← critical_eq,(state _ _ _).2.deriv] at W
  change dist ((quad c)^[i] x) (critical i c) ≤ 2*dist x c*‖dyn c i‖ at W
  have D : r*‖dyn c i‖ ≤ 4*‖critical i c‖ := O.clear.slope E
  linarith only [D,W,mul_le_mul_of_nonneg_right L.le (norm_nonneg (dyn c i))]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
