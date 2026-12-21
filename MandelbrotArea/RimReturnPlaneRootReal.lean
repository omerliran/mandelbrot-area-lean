module

public import MandelbrotArea.RimReturnPlaneRootCentral
public import MandelbrotArea.RimReturnGapInverse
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
# Physical first-entry disks from finite exclusion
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

/-- An absolute conversion from the earlier first-entry estimate
to physical disks. Only finitely many periods are excluded. -/
public theorem deep :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/8 ∧ ∀ {c z : ℂ} {R : ℝ} {n : ℕ},
      NoShort c n → 0 < R → 0 < n → Backward.Clear c z n (R/2) →
      ‖(quad c)^[n] z‖ ≤ d*R → ∃ g, Lift c g ((quad c)^[n] z) n (256*(d*R)) ∧
        g ((quad c)^[n] z) = z := by
  have p := Gap.price_pos
  let d := 1/(4096*(Gap.price+1))
  have v : 0 < d := by unfold d; positivity
  have m : 4096*(Gap.price+1)*d = 1 := mul_div_cancel₀ _ (by positivity)
  have a : d ≤ 1/8 := by linarith only [m,mul_pos p v]
  refine ⟨d,v,a,?_⟩
  intro c z R n s r N h E
  let y := (quad c)^[n] z
  have e : ‖y‖ < R/2 := by unfold y; linarith only [E,mul_le_mul_of_nonneg_right a r.le,r]
  obtain ⟨f,F,j⟩ := Gap.entry_inverse h (half_pos r) e s
  let L := (R/2-‖y‖)/(4*Gap.price)
  have l : 0 < L := F.pos
  have w : 256*(d*R) ≤ L := by
    unfold L
    rw [le_div_iff₀ (by positivity)]
    linarith only [show ‖y‖ ≤ d*R from E,congrArg (· * R) m,r,mul_pos v r]
  let ι : ℂ → ℂ := fun x ↦ (x-y)/(L:ℂ)
  have i (x) (u : x ∈ ball y (256*(d*R))) : ι x ∈ Renorm.disk := by
    apply mem_ball_zero_iff.mpr
    unfold ι
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg l.le,div_lt_one l,← dist_eq_norm]
    exact (mem_ball.mp u).trans_le w
  refine ⟨f ∘ ι,⟨N,by positivity,fun x q ↦ (F.ana _ (i x q)).comp
    ((analyticAt_id.sub analyticAt_const).div_const),?_⟩,?_⟩
  · intro x q
    rw [comp_apply,F.solves _ (i x q)]
    change y+(L:ℂ)*((x-y)/(L:ℂ))=x
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr l.ne')]
    ring
  · change f ((y-y)/(L:ℂ)) = z
    simpa only [sub_self,zero_div] using j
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
