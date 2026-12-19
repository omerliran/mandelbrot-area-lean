module

public import MandelbrotArea.RimReturnPlanePairs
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
# A univalent continuation near a regular boundary pair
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
public theorem Flow.patch (p : Flow U f H a) (h : H x ≠ 0) (n : H y ≠ 0)
    (m : Pair U f x y) : ∃ (R : ℝ) (w : ℂ) (g : ℂ → ℂ), 0 < R ∧
      w ∈ U ∧ w ∈ ball x R ∧ AnalyticOnNhd ℂ g (ball x R) ∧
      InjOn g (ball x R) ∧ f =ᶠ[𝓝 w] g := by
  obtain ⟨φ,S,i⟩ := coordinate (F:=fun z ↦ a*H z)
    (fun z j ↦ analyticAt_const.mul (p.entire z j)) (mul_ne_zero p.scale h)
  obtain ⟨ψ,D,j⟩ := coordinate p.entire n
  obtain ⟨t,b,k⟩ := Metric.isOpen_iff.mp (open_image j.op j.ana j.inj) 0
    ⟨y,j.center,j.zero⟩
  have pos : 0 < t/3 := by positivity
  have M : ∀ᶠ z in 𝓝 x, z ∈ S ∧ ‖φ z‖ < t/3 := by
    exact (i.op.eventually_mem i.center).and
      ((i.ana _ i.center).continuousAt.norm.eventually (gt_mem_nhds (by simpa [i.zero] using pos)))
  obtain ⟨R,d,u⟩ := Metric.mem_nhds_iff.mp M
  have T (z : ℂ) (l : z ∈ ball x R) : z ∈ S ∧ ‖φ z‖ < t/3 := u l
  have Q : ∀ᶠ z in 𝓝 y, z ∈ D ∧ ‖ψ z‖ < t/3 := by
    exact (j.op.eventually_mem j.center).and
      ((j.ana _ j.center).continuousAt.norm.eventually (gt_mem_nhds (by simpa [j.zero] using pos)))
  obtain ⟨w,l,r,e,s⟩ := m.hit (ball_mem_nhds _ d) (show {z | z ∈ D ∧ ‖ψ z‖ < t/3} ∈ 𝓝 y from Q)
  obtain ⟨q,v,hq⟩ := p.change i j l (T _ r).1 e
  let E (z : ℂ) := q*(φ z - φ w) + ψ (f w)
  have L (z : ℂ) (c : z ∈ ball x R) : E z ∈ ψ '' D := by
    apply k
    rw [mem_ball_zero_iff]
    apply (norm_add_le _ _).trans_lt
    rw [norm_mul,v,one_mul]
    linarith only [norm_sub_le (φ z) (φ w),(T _ c).2,(T _ r).2,s]
  obtain ⟨A,I⟩ := lift_image j.op j.ana j.inj
  refine ⟨R,w,invFunOn ψ D ∘ E,d,l,r,?_,?_,?_⟩
  · intro z c
    exact (A _ (L z c)).comp (f:=E)
      ((analyticAt_const.mul ((i.ana _ (T z c).1).sub analyticAt_const)).add analyticAt_const)
  · intro z c z' c' eq
    have H₁ := I (L _ c) (L _ c') eq
    exact i.inj (T _ c).1 (T _ c').1 (sub_left_inj.mp
      (mul_left_cancel₀ (show q ≠ 0 from norm_pos_iff.mp (by rw [v];norm_num)) (add_right_cancel H₁)))
  · filter_upwards [hq,(p.hol _ l).continuousAt.eventually (j.op.eventually_mem e)] with z a₁ a₂
    change f z = invFunOn ψ D (q*(φ z - φ w) + ψ (f w))
    rw [← a₁,j.inj.leftInvOn_invFunOn a₂]

end Plane
end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
