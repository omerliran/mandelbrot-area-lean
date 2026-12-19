module

public import MandelbrotArea.QuadTaylorCombine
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
# Directional growth of the highest surviving coefficient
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
variable {j₀ : Fin (N+1)} {z t : ℕ → ℂ}

public lemma top (b : Fin (N+1) → ℂ) (h : b ≠ 0) :
    ∃ k : Fin (N+1), b k ≠ 0 ∧ ∀ i, k < i → b i = 0 := by
  classical
  have e : ∃ i, b i ≠ 0 := by
    by_contra! u
    exact h (funext u)
  let s := Finset.univ.filter (fun i ↦ b i ≠ 0)
  obtain ⟨i,m⟩ := e
  obtain ⟨k,u,d⟩ := s.exists_max_image id ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
  refine ⟨k,(Finset.mem_filter.mp u).2,?_⟩
  exact fun i l ↦ by_contra fun a ↦ l.not_ge (d i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩))

public lemma ratio_term (v : Tendsto (fun m ↦ z m/t m) atTop (𝓝 α))
    (w : Tendsto (fun m ↦ (t m)⁻¹) atTop (𝓝 0))
    (l : i < k) :
    Tendsto (fun m ↦ (z m)^i/(t m)^k) atTop (𝓝 0) := by
  have f := (v.pow i).mul (w.pow (k-i))
  rw [zero_pow (show k-i ≠ 0 by omega),mul_zero] at f
  apply f.congr'
  filter_upwards with m
  rw [div_pow,inv_pow,← div_eq_mul_inv,← div_mul_eq_div_div,← pow_add,Nat.add_sub_of_le l.le]

public theorem leading (s : ∀ i, j₀ < i → b₁ i = 0)
    (v : Tendsto (fun m ↦ z m/t m) atTop (𝓝 α))
    (w : Tendsto (fun m ↦ (t m)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun m ↦ poly b₁ (z m)/(t m)^(j₀:ℕ)) atTop (𝓝 (b₁ j₀*α^(j₀:ℕ))) := by
  let u := fun i : Fin (N+1) ↦ if i = j₀ then b₁ j₀*α^(j₀:ℕ) else 0
  have e : ∑ i, u i = b₁ j₀*α^(j₀:ℕ) := by simp [u]
  rw [← e]
  simp only [poly,Finset.sum_div,mul_div_assoc]
  refine tendsto_finsetSum _ ?_
  intro i _
  rcases lt_trichotomy i j₀ with l|rfl|l
  · simp only [u,ite_eq_right l.ne]
    simpa only [mul_zero] using (ratio_term v w (show (i:ℕ) < j₀ from l)).const_mul (b₁ i)
  · simpa only [u,ite_true,div_pow] using (v.pow (i:ℕ)).const_mul (b₁ i)
  simp only [u,ite_eq_right l.ne',s _ l,zero_mul]
  exact tendsto_const_nhds

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
