module

public import MandelbrotArea.QuadTrackBranch
public import MandelbrotArea.LocalCubicLapDetect
public import MandelbrotArea.SurgeryMarginInner
public import MandelbrotArea.DiskPairs
public import MandelbrotArea.CubicVacancy
public import MandelbrotArea.PointwiseSplit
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
# Component and exact period from a small terminal derivative
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {b' : ℕ → ℂ}
namespace Lift
variable {f g k : ℂ → ℂ} {S : Set ℂ}
open Punctures Prefix
variable {η α ρ : ℝ}
open LocalCubic

public lemma component (s : c ∉ attracting) (v : Contacts.Deep x n 1000)
    (d : Laps.Small x n 1) (e : critical n x ≠ 0) :
    ∃ H : ↑components, x ∈ H.val ∧ period H = n+1 ∧ dist x (central H).val * jac H ≤ 2 := by
  have j : Rate.Delayed x n 1 := by
    intro i h
    rw [one_mul] at h
    exact weaker v (by norm_num : (16:ℝ) ≤ 1000) i (by omega)
  obtain ⟨H,z,rfl,t,p,q,-,-⟩ := Laps.detect s (by decide) j d e
  rw [one_mul] at q
  have u : ‖z‖ < 1 := by linarith only [t]
  have y := Nat.mod_lt n (period_pos H)
  refine ⟨H,?_,by omega,?_⟩
  · rw [← Dirichlet.image]
    exact ⟨z,mem_ball_zero_iff.mpr u,rfl⟩
  have l := Surgery.Margin.radial_jac H u
  have b : (1/2:ℝ) ≤ (1-‖z‖)^2 := by nlinarith only [t,sq_nonneg ‖z‖]
  have w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right b
    (dist_nonneg (x:=Dirichlet.g H z) (y:=(central H).val))) (jac_pos H).le
  linarith only [u,w,l]

public lemma same_component {H G : ↑components} (a : x ∈ H.val) (b : x ∈ G.val) :
    H = G := by
  by_contra v
  exact disjoint_left.mp (components_disjoint H.property G.property
    (fun e ↦ v (Subtype.ext e))) a b

public lemma common (d : IsPreconnected S) (v : S.Nonempty)
    (h : ∀ x ∈ S, ∃ H : ↑components, x ∈ H.val ∧ period H = n+1 ∧
      dist x (central H).val * jac H ≤ 2) :
    ∃ H : ↑components, period H = n+1 ∧ ∀ x ∈ S, dist x (central H).val * jac H ≤ 2 := by
  obtain ⟨y,r⟩ := v
  obtain ⟨H,k,p,-⟩ := h y r
  have i : S ⊆ interior MandelbrotArea.M := by
    intro z b
    obtain ⟨G,e,-⟩ := h z b
    exact interior_maximal (component_sub G) (component_open G.property) e
  have t := ReturnRatio.saturated (central H) d i
  rw [central_spec] at t
  refine ⟨H,p,?_⟩
  intro z b
  obtain ⟨G,e,-,f⟩ := h z b
  rwa [same_component (t ⟨y,r,k⟩ b) e]

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
