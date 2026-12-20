module

public import MandelbrotArea.RimReturnPlaneBridgeLift
public import MandelbrotArea.RimReturnPlaneSeparatorSpacing
public import MandelbrotArea.RimReturnPlaneDuoLonger
public import MandelbrotArea.RescaleShieldSamples
public import MandelbrotArea.SurgeryFlightPressureForward
public import MandelbrotArea.RimReturnPlaneDuoDepth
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
# Room for an extra first entry period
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

public lemma radius (s : InfiniteReturns c) (p : 0 < L)
    (h : ClearDisk c n (‖u‖^2/L)) (a : j ≤ n) :
    Real.sqrt (1/(L*scaleCost))*‖u‖ ≤ ‖critical j c‖ := by
  obtain ⟨x,⟨i,f,g⟩,b⟩ := first_root s.exceptional_mem.2 j
  have d : ‖u‖^2/L ≤ dist x c :=
    le_of_not_gt fun v ↦ h.avoids i (f.trans a) x (mem_ball.mpr v) g
  have Q := one_pos.trans_le scale_one
  have e := (div_le_iff₀ p).mp (d.trans b)
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Real.sq_sqrt (by positivity),div_mul_eq_mul_div,
    div_le_iff₀ (by positivity : 0 < L*scaleCost)]
  linarith only [e]

/-- A strong close return leaves room for one entire first
entry period beyond the sampled prefix, uniformly in the sample. -/
public theorem spare (s : InfiniteReturns c) (b : 1 ≤ B) (t : 1 ≤ T) (e : 0 < η)
    (h : Fine l c κ₀ B T η) :
    ∃ K d : ℝ, 1 ≤ K ∧ 0 < d ∧
    ∀ᶠ a in l, let k := κ₀ a; Shielded c k B ∧ ∃ n G p v, Marker c k n G p v K ∧
                 ∀ j ≤ k+(n+1), d*‖critical k c‖ ≤ ‖critical j c‖ := by
  obtain ⟨L,y,Y⟩ := Revisit.lag_clear b t e
  obtain ⟨A,θ,T₀,_,Z⟩ := Revisit.Separator.WeakReturn.spacing b t
  obtain ⟨K,j₀,U⟩ := FlightPressure.entry b T₀
  have u := one_pos.trans y
  have Q := one_pos.trans_le scale_one
  refine ⟨K,Real.sqrt (1/(L^(1+1)*scaleCost)),j₀,by positivity,?_⟩
  filter_upwards [h (1/L^(1+1)) (by positivity)] with a H
  obtain ⟨f,i,j,g⟩ := H
  obtain ⟨n,G,p,v,m,M⟩ := U s f
  refine ⟨f,n,G,p,v,m,?_⟩
  have P := g.bounded
  have V := g.next
  rw [Moment.point,norm_div,div_le_iff₀ (norm_pos_iff.mpr (s.no_center _))] at P V
  obtain ⟨i₀,w,w₀,_⟩ := Z s f g.first g.last P V
  have z := M _ w₀
  have q := Y (m := 1) s f g (by rw [mul_one_div,div_self (by positivity)])
  intro j h₁
  apply radius s (by positivity) q
  simp only [one_mul]
  exact h₁.trans (Nat.add_le_add_left (Nat.succ_le_of_lt (z.trans_lt w)) _)

end Bridge
end Ordered

end Duration

end Exchange


end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
