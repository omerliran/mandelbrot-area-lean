module

public import MandelbrotArea.RimReturnPlaneSeparatorGraft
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
# Shorter strong periods with controlled complementary segments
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

/-- Uniform split based on *any* earlier visit of bounded
relative size. The duration supplied by the hit is no larger
than that of the given visit. -/
public theorem ancestor (s : InfiniteReturns c) (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T η θ : ℝ, 1 ≤ T ∧ 0 < η ∧ 0 < θ ∧
      ∀ {k j : ℕ}, Shielded c k B → j < k → ‖critical j c‖ ≤ C*‖critical k c‖ →
        ∃ m ≤ j, ∃ i, Portion c k i m B T η ∧
          ‖critical m c‖ ≤ T*‖critical k c‖ ∧ θ ≤ ‖dyn c (m+1)‖ := by
  obtain ⟨L,δ,t,p,F⟩ := Sweep.deep b a
  obtain ⟨A,y,G⟩ := FlightWindow.source b
  let T := max (L+1) (32*L/δ^2)
  let η := min (min 1 (1/(128*L)*δ^2/192)/A) (δ^2/(256*L)/A)
  let θ := δ/(32*L*A)
  have q := one_pos.trans_le y
  have r := one_pos.trans_le t
  have J : L+1 ≤ T := le_max_left ..
  refine ⟨T,η,θ,by linarith only [J,t],by unfold η; positivity,by unfold θ; positivity,?_⟩
  intro k j h l z
  obtain ⟨R,u,v,_,H⟩ := F s h
  obtain ⟨m,d,g,w,Z,e⟩ := H j l z
  have Ω := G s h (norm_nonneg _)
  have K := norm_pos_iff.mpr (s.no_center k)
  have P : ‖critical k c‖ ≤ R := by linarith only [u,K]
  let i := k-m-1
  have I : i+1 = k-m := by unfold i; omega
  refine ⟨m,d,i,graft s y t p h Z I e P v (Ω.earlier _ (by unfold i; omega)),?_,?_⟩
  · have U := dist_triangle (critical m c) (critical k c) 0
    rw [dist_zero_right,dist_zero_right] at U
    linarith only [U,Z.interior,v,mul_le_mul_of_nonneg_right J K.le]
  have X := (v.trans (mul_le_mul_of_nonneg_left (Ω.earlier m (d.trans l.le)) r.le))
  unfold θ
  rw [div_le_iff₀ (by positivity),Rescaling.critical_step]
  linarith only [Sweep.depth_floor s.exceptional_mem.2 Z P p e,
    mul_le_mul_of_nonneg_right X (norm_nonneg (dyn c m))]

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
