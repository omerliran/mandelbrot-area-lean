module

public import MandelbrotArea.RimReturnPlaneDuoAnnulus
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
# Moving the revisit test to any later shielded time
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
variable {l₁ l₂ i₁ i₂ j₁ j₂ : ℕ} {Z : Set ℂ} {C₀ C₁ : ℝ}

namespace Revisit

/-- Change the normalization from k to a longer time n. -/
public theorem retarget (s : Revisit c k i j T η ε) (a : 0 < ‖critical k c‖)
    (b : 0 < ‖critical n c‖) (m : k ≤ n) (y : 0 ≤ T) (z : 0 ≤ ε)
    (e : ‖critical k c‖ ≤ K*‖critical n c‖) :
    Revisit c n i j (T*K) η (ε*K) := by
  refine ⟨s.first,s.last.trans m,s.strong,?_,?_,?_⟩
  · have v := s.bounded
    rw [Moment.point,norm_div,div_le_iff₀ a] at v
    rw [Moment.point,norm_div,div_le_iff₀ b,mul_assoc]
    exact v.trans (mul_le_mul_of_nonneg_left e y)
  · have v := s.next
    rw [Moment.point,norm_div,div_le_iff₀ a] at v
    rw [Moment.point,norm_div,div_le_iff₀ b,mul_assoc]
    exact v.trans (mul_le_mul_of_nonneg_left e y)
  have v := s.gap
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ a] at v
  rw [Moment.point,Moment.point,scale_dist,div_le_iff₀ b,mul_assoc]
  exact v.trans (mul_le_mul_of_nonneg_left e z)

public theorem later_shield (y : WideFlat.Shield c n ‖critical k c‖ A)
    (z : ‖critical n c‖ ≤ M*‖critical k c‖) :
    Shielded c n (M^2*A) := by
  intro i l x e
  have H := pow_le_pow_left₀ (norm_nonneg _) z 2
  rw [mul_pow] at H
  rw [mul_assoc]
  exact H.trans (mul_le_mul_of_nonneg_left (y x ⟨i,l,e⟩) (sq_nonneg _))

public theorem fixed_spacing (b : 1 ≤ B) (a : 1 ≤ T) (e : 0 < η) :
    ∃ d : ℝ, ∃ N : ℕ, 0 < d ∧ ∀ {c : ℂ} {k i j : ℕ} {ε : ℝ},
      InfiniteReturns c → Shielded c k B → Revisit c k i j T η ε →
      0 < ε → ε ≤ d → k < i + N*(j-i) := by
  obtain ⟨A,u,F⟩ := FlightWindow.source b
  obtain ⟨N,_,W⟩ := spacing b a u e
  let w := min 1 (η/(16*T*A))
  have t := one_pos.trans_le a
  have v := one_pos.trans_le u
  have p : 0 < w := by unfold w;positivity
  let L := 1+8*T/w
  have J : 0 < L := by unfold L;positivity
  refine ⟨w/(16*L^N),N,by positivity,?_⟩
  intro c k i j ε s h g l r
  apply W (F s h (norm_nonneg _)) g p (min_le_left _ _) (min_le_right _ _) l
  rw [le_div_iff₀ (by positivity : 0 < 16*L^N)] at r
  unfold L at r
  linarith only [r]

end Revisit

end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
