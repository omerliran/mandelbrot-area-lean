module

public import MandelbrotArea.QuadWindowExpand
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
# Uniform inverse disks through both the initial parameter and the center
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
namespace Window
variable {H H' : ↑components}
/-- No increase in the moment exponent is required to pass from the initial
parameter through the center and onto an arbitrarily large fixed disk. -/
public theorem full (a : 1 ≤ A) (m : 0 < B) (w : 0 < η) (j : η ≤ 1/2) (h : A < R) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L → reserve c n (4*η) ≤ B →
      ∃ (H : ↑components) (g : ℂ → ℂ), period H = n+1 ∧
        Disk (model n) (central H).val R g univ ∧ g (model n c) = c := by
  obtain ⟨d,t⟩ := tiny
  have b := t.inner_lt
  unfold aperture at b
  obtain ⟨ρ,t₀,t₁,y⟩ := radius t.pos (by linarith only [b,a] : d < A)
  let K := max R (1/d)
  have l : R ≤ K := le_max_left _ _
  have u : 1 ≤ K := a.trans (h.le.trans l)
  have v : 1 ≤ K*d := (div_le_iff₀ t.pos).mp (le_max_right _ _)
  obtain ⟨T,e,i⟩ := expand m t u v (by positivity : 0 < η/8) (by linarith only [j])
  obtain ⟨L,o,z⟩ := hop u m w j t₀ t₁ (show 0 < T by linarith only [e])
  refine ⟨L,o,?_⟩
  intro c n s p f b₀ q
  have d₀ := Rescaling.Span.Motion.floor s (weaker b₀ (by linarith only [o]))
  have k : d ≤ ‖model n c‖ := by linarith only [d₀,b]
  have r := model_size f
  have r₀ := r.trans_lt h
  obtain ⟨x,x₀,x₁⟩ := y _ k r
  have a₀ := absolute u v k (r₀.le.trans l)
  obtain ⟨g,hg⟩ := z p a₀ b₀ q
  have b₁ := hg.right x x₁
  obtain ⟨H,G,d₁,d₂,d₃⟩ := i (x:=g x) s p (by rw [b₁]; exact x₀) (hg.range x₁).1 (hg.range x₁).2
  rw [b₁] at d₃
  have q₀ : ‖x‖ < K := by linarith only [x₀,k,r₀,l]
  have y₀ : 0 < ρ*‖model n c‖ := mul_pos t₀ (t.pos.trans_le k)
  have y₁ := same (mem_ball_zero_iff.mpr q₀) x₁ d₂.analytic hg.analytic
    d₂.right hg.right d₃
  have y₂ := y₁ (show model n c ∈ _ from
    ⟨mem_ball_zero_iff.mpr (r₀.trans_le l),mem_ball_self y₀⟩)
  exact ⟨H,G,d₁,⟨d₂.origin,d₂.analytic.mono (ball_subset_ball l),
    fun _ m ↦ d₂.right _ (ball_subset_ball l m),mapsTo_univ _ _⟩,
    y₂.trans hg.left.self_of_nhds⟩

end Window

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
