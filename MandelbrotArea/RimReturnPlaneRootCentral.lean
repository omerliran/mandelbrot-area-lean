module

public import MandelbrotArea.RimReturnPlaneRootZero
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
# Uniform central inverse disks at all scales and durations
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

/-- Every orbit with fixed preterminal clearance and a sufficiently
small final value has a large inverse disk. The orbit can start
anywhere, and the duration is unrestricted. -/
public theorem central (a : 0 < α) :
    ∃ d : ℝ, 0 < d ∧ d ≤ α/4 ∧
    ∀ {c z u : ℂ} {n : ℕ}, c ∉ attracting → u ≠ 0 →
      0 < n → Continuation.Avoid c u z n α →
      ‖(quad c)^[n] z‖ ≤ d*‖u‖ →
      ∃ G, Lift c G ((quad c)^[n] z) n (256*(d*‖u‖)) ∧
        G ((quad c)^[n] z) = z := by
  obtain ⟨D,p,F⟩ := zero_chart a (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  let d := min (D/2049) (α/4)
  have e : 0 < d := lt_min (by positivity) (by positivity)
  have m : d ≤ D/2049 := min_le_left ..
  refine ⟨d,e,min_le_right ..,?_⟩
  intro c z u n s h t H Y
  let R := d*‖u‖
  let y := (quad c)^[n] z
  let L := 2048*R
  let χ : ℂ → ℂ := fun u ↦ y+(L:ℂ)*u
  have v := norm_pos_iff.mpr h
  have r : 0 < R := mul_pos e v
  have l : 0 < L := by unfold L; positivity
  have V : (L:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr l.ne'
  have J : Univalent.Sheet χ := by
    refine ⟨fun _ _ ↦ analyticAt_const.add (analyticAt_const.mul analyticAt_id),?_⟩
    intro x _ w _ E
    exact mul_left_cancel₀ V (add_left_cancel E)
  have Z : ‖y‖ ≤ R := Y
  have Q : MapsTo χ Renorm.disk (ball 0 (2049*R)) := by
    intro w g
    have I : ‖(L:ℂ)*w‖ < L := by
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg l.le]
      exact mul_lt_of_lt_one_right l (mem_ball_zero_iff.mp g)
    rw [mem_ball_zero_iff]
    unfold χ
    unfold L at I
    linarith only [norm_add_le y ((L:ℂ)*w),Z,I]
  have W : (0:ℂ) ∈ χ '' ball 0 (1/2) := by
    refine ⟨-y/(L:ℂ),?_,?_⟩
    · rw [mem_ball_zero_iff,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg l.le,
        div_lt_iff₀ l]
      unfold L
      linarith only [Z,r]
    simp only [χ,mul_div_cancel₀ _ V,add_neg_cancel]
  have U : 2049*R ≤ D*‖u‖ := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_right m v.le]
  have O : χ 0 = y := by simp [χ]
  have E : ‖deriv χ 0‖/8 = 256*R := by
    have A : deriv χ 0 = L := by
      simpa only [mul_one] using (((hasDerivAt_id' (0:ℂ)).const_mul (L:ℂ)).const_add y).deriv
    rw [A,Complex.norm_real,Real.norm_of_nonneg l.le]
    unfold L
    ring
  have P := F s h (by positivity) U J Q W H t O.symm
  rwa [E,O] at P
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
