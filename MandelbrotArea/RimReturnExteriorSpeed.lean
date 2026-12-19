module

public import MandelbrotArea.RimReturnExteriorBox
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
# Uniform control of position ratios along the inverse chart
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
namespace ExteriorLift
open MandelbrotArea.Periods.Ramified.Landing.FullPull.Exterior
variable {α η ρ : ℝ} {S : Set ℂ}

open Lift (change stretch_ge Disk inverse_rate estimate)

public structure Data (c : ℂ) (n : ℕ) (ρ η K ε : ℝ) : Prop where
  time : 0 < n
  depth : ∀ i < n, 4 ≤ stretch c n i
  scale : ∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K
  bounds : ∀ a, a ∈ frame c n ρ η → Bounds a n ε

public theorem data (k : 1 ≤ K) (e : 0 < ε) (j : η ≤ 1/2) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ} {A ρ : ℝ}, 0 < n →
      Scale c n ‖critical n c‖ A → (∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K) →
      Contacts.Deep c n L → Data c n ρ η K ε := by
  obtain ⟨T,t,q⟩ := bounds k e
  refine ⟨Real.exp (2*T),by linarith only [t,Real.add_one_le_exp (2*T)],?_⟩
  intro c n A ρ a s u d
  have f (i) (l : i < n) : 2*T ≤ stretch c n i := stretch_ge d s l
  refine ⟨a,fun i l ↦ (show 4 ≤ 2*T by linarith only [t]).trans (f i l),u,?_⟩
  rintro x ⟨b,h⟩
  have p := u _ b
  exact q a p (retain f (by linarith only [t]) j h p)

public lemma speed (p : Scale c n ‖critical n c‖ A)
    (q : Data c n ρ η K (η*(1-ρ)/4)) (w : 0 < η) (k : η ≤ 1/2)
    (v : ρ < 1) (j : r ≤ ρ) (h : Disk (change c n) c r g (box c n η))
    (l : i < n) (m : z ∈ ball (0:ℂ) r) :
    ‖Prefix.velocity (g z) i-Prefix.velocity (g z) n‖*‖deriv g z‖ ≤ η/2*stretch c n i := by
  have t : g z ∈ frame c n ρ η :=
    ⟨by rw [h.right z m]; exact (mem_ball_zero_iff.mp m).le.trans j,h.range m⟩
  have b := q.bounds _ t
  have d : 0 < stretch c n i := by linarith only [q.depth _ l]
  exact estimate d w v (relative d k l t.2).2 (b.ratios i l)
    (inverse_rate p v j h m) (norm_nonneg _) (norm_nonneg _)

end ExteriorLift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
