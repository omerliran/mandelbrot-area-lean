module

public import MandelbrotArea.RimReturnChartWeight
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
# Concentration forced by weak visits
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
variable {O W J : Set ℂ} {e q h : ℂ → ℂ}
/-- A uniform lower test on any small disk in the critical coordinate
forces mass on the terminal disk, with a single transfer error. -/
public theorem concentrate (Ω : FlightWindow.Source c k ‖u‖ R A B δ)
    (l : i ≤ k) (b : Budget c 0 F X)
    (j : ‖dyn c (i+1)‖ < ε) (e : ε ≤ 1/2)
    (p : 0 < s) (q : s + ‖x‖ ≤ 1/(256*A))
    (f : ∀ z ∈ ball x s, C ≤ ‖zoom u F z‖) :
    s^2*π*C ≤ (∫ z in ball (critical i c) (ε*‖u‖), ‖F z‖) + X := by
  have v := Ω.pos
  have a := Ω.norm
  have a₀ := one_pos.trans_le a
  have t : ‖u‖ ≤ 2 := Ω.final ▸ critical_bound Ω.returns.exceptional_mem.1 k
  have d : ball (u*x) (‖u‖*s) ⊆ ball (0:ℂ) (‖u‖/(256*A)) := by
    apply ball_subset_ball'
    rw [dist_zero_right,norm_mul,← mul_add,div_eq_mul_one_div ‖u‖]
    exact mul_le_mul_of_nonneg_left q v.le
  have g : ball (0:ℂ) (‖u‖/(256*A)) ⊆ ball 0 4 :=
    ball_subset_ball ((div_le_iff₀ (by positivity)).mpr (by linarith only [a,t]))
  have w := b.integrable.mono_set g
  exact (lower (norm_pos_iff.mp v) p (w.mono_set d) f).trans
    ((setIntegral_mono_set w.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun _ h ↦ d h)).trans (dispatch_disk Ω l b j e))

/-- A local upper test at the visit yields a lower bound on its derivative. -/
public theorem compare (Ω : FlightWindow.Source c k ‖u‖ R A B δ)
    (l : i ≤ k) (b : Budget c 0 F X)
    (j : ‖dyn c (i+1)‖ < ε) (e : ε ≤ 1/2)
    (p : 0 < s) (q : s + ‖x‖ ≤ 1/(256*A))
    (f : ∀ z ∈ ball x s, C ≤ ‖zoom u F z‖)
    (g : ∀ z ∈ ball (critical i c/u) ε, ‖zoom u F z‖ ≤ M) :
    s^2*π*C ≤ ε^2*π*M + X := by
  have v := Ω.pos
  have v₀ := norm_pos_iff.mp v
  have t : ‖u‖ ≤ 2 := Ω.final ▸ critical_bound Ω.returns.exceptional_mem.1 k
  have d : ball (critical i c) (ε*‖u‖) ⊆ ball (0:ℂ) 4 :=
    ball_subset_ball' (by
      rw [dist_zero_right]
      linarith only [critical_bound Ω.returns.exceptional_mem.1 i,t,
        mul_le_mul_of_nonneg_right e v.le])
  apply (concentrate Ω l b j e p q f).trans
  apply add_le_add_left
  have h := b.integrable.mono_set d
  rw [mul_comm ε] at h ⊢
  have w : u * (critical i c/u) = critical i c := mul_div_cancel₀ _ v₀
  have r := upper v₀ ((norm_nonneg _).trans_lt j)
    (show IntegrableOn F (ball (u*(critical i c/u)) (‖u‖*ε)) by rwa [w]) g
  rwa [w] at r

end Chart

end FlightPressure

end
end MandelbrotArea.Periods.Surgery
