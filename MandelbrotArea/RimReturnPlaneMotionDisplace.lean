module

public import MandelbrotArea.RimReturnPlaneMotionCommon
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
# Changing the endpoint along an inverse branch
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

open Punctures.Contacts
variable {I₀ J₁ : ι → ℕ}

/-- The image of a fixed marked point stays in the inner disk
through any given finite number of lags. -/
public lemma mark_stays (s : InfiniteReturns c)
    (b₀ : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (w : ∀ ε : ℝ, 0 < ε → ∀ᶠ v in l, Shielded c (κ₀ v) B ∧
      Revisit c (κ₀ v) (I₀ v) (J₁ v) T η ε) (p : 0 < r) (n : ℕ) :
    ∀ᶠ v in l, ∀ i ≤ n, dist ((quad c)^[i*(J₁ v-I₀ v)] (critical (I₀ v) c))
      (critical (I₀ v) c) ≤ r*‖critical (κ₀ v) c‖ := by
  have P := one_pos.trans_le t
  have H : ∀ᶠ v in l, ∀ m ∈ Iic n, dist (sample (I₀ v) (J₁ v) m c) 1 < r/T :=
    (eventually_all_finite (finite_Iic _)).mpr fun m _ ↦
      Metric.tendsto_nhds.mp (sample_limit s b₀ t e w m) _ (div_pos p P)
  filter_upwards [H,w _ one_pos] with v h g i j
  have B₁ := (mul_le_mul_of_nonneg_right g.2.bounded dist_nonneg).trans
    ((le_div_iff₀' P).mp (h i j).le)
  rwa [← lag_power_zero s,lag_power s,mul_zero,add_zero,norm_div,
    ← dist_eq_norm,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at B₁

/-- A small displacement in the target of an inverse branch
moves its value by at most the distance to any omitted point. -/
public lemma move_omitting (h : Lift c g w n d) (b : 8*dist z w < d)
    (t : d ≤ dist ((quad c)^[n] x) w) : dist (g z) x ≤ 2*dist (g w) x := by
  have A : x ∉ g '' ball w d := by
    rintro ⟨y,u,rfl⟩
    rw [h.inv _ u] at t
    exact t.not_gt (mem_ball.mp u)
  have f : d*‖deriv g w‖/4 ≤ dist x (g w) :=
    le_of_not_gt fun i ↦ A (koebe_quarter' h.ana h.inj (mem_ball.mpr i))
  rw [dist_comm x] at f
  linarith only [dist_triangle (g z) (g w) x,(physical_growth h.ana h.inj b).1,
    mul_le_mul_of_nonneg_right b.le (norm_nonneg (deriv g w)),f]

/-- A single inverse branch controls every intermediate position
using the omitted marked point at each level. -/
public lemma shift_chain {q : ℕ} (p : 0 < q)
    (g₀ : Lift c g y (n*q) (r/4)) (w₀ : 8*dist w y < r/4)
    (a : r ≤ dist y x)
    (b : ∀ j ≤ n, dist ((quad c)^[j*q] x) x ≤ r/2) (j : ℕ) (u : j < n) :
    dist ((quad c)^[j*q] (g w)) x ≤ 2*dist ((quad c)^[j*q] (g y)) x := by
  have H := g₀.suffix (Nat.mul_lt_mul_of_pos_right u p)
  apply move_omitting H w₀ (x:=x)
  rw [← Nat.sub_mul]
  have K := b (n-j) (Nat.sub_le ..)
  have D := dist_triangle y ((quad c)^[(n-j)*q] x) x
  rw [dist_comm y ((quad c)^[(n-j)*q] x)] at D
  linarith only [D,K,a,g₀.radius]

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
