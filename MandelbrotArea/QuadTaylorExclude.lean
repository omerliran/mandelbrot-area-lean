module

public import MandelbrotArea.QuadTaylorScale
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
# Fixed-order approximation contradicts a bounded transfer defect at a deep return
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
public theorem exclude (k : 1 ≤ K) (p : 0 ≤ X) (N : ℕ) :
    ∃ R : ℝ, K ≤ R ∧ ∀ {c a v : ℂ} {n : ℕ} {F H : ℂ → ℂ},
      ‖c‖ ≤ 2 → 0 < n → Scale c n ‖critical n c‖ K →
      Contacts.Deep c n (1000*R) → Budget c 0 F X → View (critical n c) 0 F H a v R →
      ‖a‖ ≤ 2 → ‖v‖ ≤ 2 → 1 ≤ 2*K*‖H 0‖ →
      ¬ Fits H N R (1/R) := by
  have i := one_pos.trans_le k
  obtain ⟨D,h⟩ := Packet.bounded K (2*K*X) (4*K) N
  let R := max K D
  have j : K ≤ R := le_max_left _ _
  have r := i.trans_le j
  refine ⟨R,j,?_⟩
  rintro c a v n F H u y s d g t a₀ v₀ w ⟨b,l⟩
  have z : 1 ≤ 2*K*‖b‖ := w.trans
    (mul_le_mul_of_nonneg_left (Fits.norm_lower r l) (by positivity))
  have o := pos_of_mul_pos_right (one_pos.trans_le z) (by positivity : 0 ≤ 2*K)
  let x := (↑‖b‖:ℂ)⁻¹
  have e : ‖x‖ = ‖b‖⁻¹ := by
    unfold x
    rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg o.le]
  have m : ‖x‖ ≤ 2*K := by rw [e,inv_eq_one_div,div_le_iff₀ o]; exact z
  have f {z : ℂ} (l : ‖z‖ ≤ 2) : ‖x*z‖ ≤ 4*K := by
    rw [norm_mul]
    linarith only [mul_le_mul m l (norm_nonneg _) (by positivity)]
  let q : Packet K (2*K*X) (4*K) N :=
    ⟨c,n,R,_,x*a,x*v,x • b,u,y,s,d,k.trans j,
    (multiply g x).increase (mul_le_mul_of_nonneg_right m p),f a₀,f v₀,
    by rw [norm_smul,e,inv_mul_cancel₀ o.ne'],
    fun _ j₀ ↦ normalize t x (by linarith only [m,i]) l r j₀⟩
  exact (h q).not_ge (le_max_right _ _)

end Jet

end Flight

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
