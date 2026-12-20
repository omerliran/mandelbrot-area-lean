module

public import MandelbrotArea.RimReturnPlaneSeparatorPull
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
# A bounded iterate on the lifted disk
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
namespace Separator
variable {I₀ J₁ : ι → ℕ} {Z₁ : ι → ℂ} {Y₁ : ι → ℂ → ℂ}

open Rescaling Rescaling.Growth
open Complex (exp)
variable {D H : ℝ}
variable {𝒱 : Set (ℂ → ℂ)} {β : ℝ}
variable {Z F₁ : ℂ → ℂ}
open Rescaling.Span
open Punctures.Contacts

open Gap.ContactsAtScale
open Gap.Rotor Sweep.NearlyNeutral
namespace WeakReturn
variable {Q h j₀ : ℕ} {W₁ : ι → ℂ} {κ₁ : ℝ}

public lemma lift_close (p : 0 < L) (t : 0 < τ) (e : ε ≤ τ^2)
    (h : dist y (quad c x) < ε*L^2) :
    ∃ w, quad c w = y ∧ dist w x < τ*L := by
  obtain ⟨w,v,A⟩ := root_near c y x
  refine ⟨w,v,(sq_lt_sq₀ dist_nonneg (by positivity)).mp ?_⟩
  rw [mul_pow]
  exact (A.trans_lt h).trans_le (mul_le_mul_of_nonneg_right e (sq_nonneg _))

public lemma lift_disk (p : 0 < L) (t : 1 ≤ T) (d₂ : d ≤ 1)
    (r : d*(2*T+3) ≤ δ) (u : ‖w‖ ≤ (T+1)*L)
    (h : dist x w < d*L) : dist (quad c x) (quad c w) < δ*L^2 := by
  have I := one_pos.trans_le t
  have J : ‖x+w‖ ≤ (2*T+3)*L := by
    rw [dist_eq_norm] at h
    linarith only [norm_add_le x w,norm_sub_norm_le x w,h,u,mul_le_mul_of_nonneg_right d₂ p.le]
  rw [separate,← dist_eq_norm]
  calc
    _ ≤ (2*T+3)*L*dist x w := mul_le_mul_of_nonneg_right J dist_nonneg
    _ < (2*T+3)*L*(d*L) := mul_lt_mul_of_pos_left h (by positivity)
    _ ≤ δ*L^2 := by linarith only [mul_le_mul_of_nonneg_right r (sq_nonneg L)]

public lemma Buffer.lift (G : Buffer c z m L (T^2) δ ε)
    (p : 0 < L) (t : 1 ≤ T) (d₂ : d ≤ 1) (r : d*(2*T+3) ≤ δ)
    (q : 0 < τ) (a : τ ≤ 1) (e : ε ≤ τ^2)
    (b : ‖x‖ ≤ T*L) (h : dist z (quad c x) < ε*L^2) :
    ∃ w, dist w x < τ*L ∧ 1 ≤ ‖mulAt c w (m+1)‖ ∧
      (∀ v, dist v w < d*L → ‖(quad c)^[m+1] v‖ ≤ (T^2+2)*L) ∧
      ∃ v, (quad c)^[m+1] v = 0 ∧ dist v w < τ*L := by
  obtain ⟨w,o,A⟩ := lift_close p q e h
  have X : ‖w‖ ≤ (T+1)*L := by
    rw [dist_eq_norm] at A
    linarith only [A,b,norm_sub_norm_le w x,mul_le_mul_of_nonneg_right a p.le]
  refine ⟨w,A,root_repels ((by positivity : 0 < L^2/4).trans_le G.separation) o
    G.fixed G.repels,?_,?_⟩
  · intro v V
    have Z := lift_disk (c:=c) p t d₂ r X V
    rw [o] at Z
    have H := G.control _ Z
    rw [← commute,root_distance] at H
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [mul_pow]
    exact H.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by nlinarith [sq_nonneg T] : 1 ≤ T^2+2) (by decide)) (sq_nonneg _))
  obtain ⟨y,Y,H⟩ := G.find
  rw [← o] at Y
  obtain ⟨v,Q,E⟩ := lift_close p q e Y
  exact ⟨v,by rw [iterate_succ_apply,Q,H],E⟩

end WeakReturn

end Separator

end Revisit
end Duo

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
