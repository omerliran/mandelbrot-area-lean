module

public import MandelbrotArea.QuadTaylorSeparation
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
# Disks with small loss exclude every nonzero polynomial regular part
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
noncomputable section

open Expansion Julia Envelope Recurrence Rescaling.Span.Powers
variable {a x z c y u v w : ℂ} {n q i j k l m N : ℕ}
variable {R r d δ A B C D E T X Y : ℝ} {b : ℕ → ℂ}

open MeasureTheory
variable {F G H : ℂ → ℂ} {U V : Set ℂ} {a₀ a₁ : ℂ} {ε t K : ℝ}
open scoped ComplexConjugate
open Cutoff
open Pushforward (band closedBand band_closure closedBand_compact band_constant band_measurable)
namespace Bands

open Effective
namespace Test
variable {M L J P Y Z : ℂ} {f g h : ℂ → ℂ} {b' : ℕ → ℂ}
namespace Flight
open Punctures
variable {d₀ : ℝ} {p : ℕ} {ϕ ψ : ℂ → ℝ}
namespace Jet
variable {b₁ b₂ : Fin (N+1) → ℂ} {q₁ q₂ : ℝ} {α β : ℂ}
/-- Every fixed loss threshold admits a test radius that works arbitrarily
far from zero in each direction. -/
@[expose] public def Traces (s : ℂ) (F : ℂ → ℂ) :=
  ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ θ : ℂ, θ ≠ 0 →
    ∀ᶠ m : ℕ in atTop, ∃ z ∈ closedBall ((m:ℂ)*θ) r, deficit (F z) (send s F z) ≤ δ

public lemma along {z : ℕ → ℂ} {θ : ℂ}
    (l : ∀ᶠ m : ℕ in atTop, z m ∈ closedBall ((m:ℂ)*θ) r) :
    Tendsto (fun m ↦ z m/(m:ℂ)) atTop (𝓝 θ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop (a:=r) tendsto_natCast_atTop_atTop)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
  filter_upwards [l,eventually_gt_atTop 0] with m h t
  rw [div_sub' (Nat.cast_ne_zero.mpr t.ne' : (m:ℂ) ≠ 0),norm_div,Complex.norm_natCast]
  rw [mem_closedBall,dist_eq_norm] at h
  exact div_le_div_of_nonneg_right h (by positivity)

public theorem forbidden (a v s : ℂ) (q : s ≠ 0) (b : b₁ ≠ 0) :
    ¬Traces s (series a v b₁) := by
  intro h
  obtain ⟨θ,t,δ,d,j⟩ := separation a v s q b
  obtain ⟨r,_,e⟩ := h δ d
  have u := e θ t
  rw [eventually_atTop] at u
  obtain ⟨n,u⟩ := u
  choose! z m l using u
  have f := j z (along (r:=r) ((eventually_ge_atTop n).mono m))
  obtain ⟨k,p,y⟩ := (f.and (eventually_ge_atTop n)).exists
  exact p.not_ge (l k y)

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
