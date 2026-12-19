module

public import MandelbrotArea.QuadHighMargin
public import MandelbrotArea.QuadTrackBranch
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
# A full inverse branch from an arbitrary bounded moment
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
open Punctures Prefix Flight.Jet
namespace High
variable {α η ρ : ℝ}
open Lift

public theorem branch (a : 1 ≤ A) (m : 0 < B) (N : ℕ)
    (t : 0 < ρ) (v : ρ < 1) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, 0 < n →
      Scale c n ‖critical n c‖ A → Contacts.Deep c n L → energy c n N ≤ B →
      ∃ g : ℂ → ℂ, Lift.Branch c n ρ g := by
  obtain ⟨w,j,_⟩ := width_ok N
  let K := max (2*A) (A/(1-ρ))
  have b := sub_pos.mpr v
  have e : 0 < (width N)*(1-ρ)/4 := by positivity
  have b₀ : 2*A ≤ K := le_max_left _ _
  have b₁ : A ≤ K*(1-ρ) := (div_le_iff₀ b).mp (le_max_right _ _)
  obtain ⟨L,l,d⟩ := High.data (K:=K) (by linarith only [b₀,a]) e m N
  refine ⟨L,l,?_⟩
  intro c n h p u k
  have q := d h p (fun _ ↦ Lift.scale p v b₀ b₁) u k
  obtain ⟨g,y⟩ := Lift.inverse p q w j t v
  have f (z : ℂ) (m : z ∈ ball (0:ℂ) ρ) : g z ∈ frame c n ρ (width N) :=
    ⟨by rw [y.right z m]; exact (mem_ball_zero_iff.mp m).le,y.range m⟩
  exact ⟨g,y.origin,y.analytic,y.injective,fun z m ↦ by rw [Lift.factor p,y.right _ m],
    fun z m _ l ↦ state_regular (q.scale _ (f z m).1) l,
    fun z m ↦ (q.bounds _ (f z m)).deep⟩

public theorem nonattracting (a : 1 ≤ A) (m : 0 < B) (N : ℕ)
    (t : 0 < ρ) (v : ρ < 1) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ}, c ∉ attracting → 0 < n →
      ‖dyn c (n+1)‖ ≤ A → Contacts.Deep c n L → energy c n N ≤ B →
      ∃ g : ℂ → ℂ, Lift.Branch c n ρ g := by
  obtain ⟨L,l,h⟩ := High.branch (a.trans (le_max_left A 1024)) m N t v
  refine ⟨L,l,?_⟩
  intro c n s p y d b
  have e := Rescaling.Span.Motion.floor s (weaker d (by linarith only [l]))
  have u : 1 ≤ max A 1024 * ‖model n c‖ := by
    linarith only [e,mul_le_mul_of_nonneg_right (le_max_right A 1024) (norm_nonneg (model n c))]
  exact h p ⟨a.trans (le_max_left _ _),rfl,(model_size y).trans (le_max_left _ _),u⟩ d b

end High

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
