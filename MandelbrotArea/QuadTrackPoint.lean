module

public import MandelbrotArea.QuadTrackReserve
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
# A common threshold controlling all indices on the parameter region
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
public structure Bounds (a : ℂ) (n : ℕ) (ε : ℝ) : Prop where
  regular : deriv (model n) a ≠ 0
  deep : Contacts.Deep a n 1000
  earlier : ∀ i < n, ‖Prefix.rate a i‖ ≤ ε*stretch a n i*‖Prefix.rate a n‖
  ratios : ∀ i < n, ‖Prefix.velocity a i - Prefix.velocity a n‖ ≤ ε*stretch a n i*‖Prefix.rate a n‖

public lemma thresholds (k : 1 ≤ K) (e : 0 < ε) :
    ∃ L C : ℝ, 6000 ≤ L ∧ 1 ≤ C ∧
    ∀ {c : ℂ} {n : ℕ}, 0 < n → Scale c n ‖critical n c‖ K →
    Contacts.Deep c n L → C*Weight.energy c n ≤ 1 → Bounds c n ε := by
  obtain ⟨L₀,C₀,_,_,p⟩ := Weight.criterion k
  obtain ⟨L₁,C₁,u,y,q⟩ := Prefix.earlier k e
  obtain ⟨L₂,C₂,_,_,g⟩ := Ratio.ratios k e
  let L := max L₀ (max L₁ L₂)
  let C := max C₀ (max C₁ C₂)
  have i : 6000 ≤ L := u.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨L,C,i,y.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro c n m s d w
  have b := param_bound m (weaker d (by linarith only [i]))
  have cost {x : ℝ} (a : x ≤ C) :=
    (mul_le_mul_of_nonneg_right a (Weight.nonnegative c n)).trans w
  refine ⟨fun z ↦ (cost (le_max_left _ _)).not_gt
    (p b m (weaker d (le_max_left _ _)) s.upper s.lower z),
    weaker d (by linarith only [i]),?_,?_⟩
  · exact fun i l ↦ q b s l (weaker d ((le_max_left _ _).trans (le_max_right _ _)))
      (cost ((le_max_left _ _).trans (le_max_right _ _)))
  · exact fun i l ↦ g b s l (weaker d ((le_max_right _ _).trans (le_max_right _ _)))
      (cost ((le_max_right _ _).trans (le_max_right _ _)))

public structure Data (c : ℂ) (n : ℕ) (ρ η K ε : ℝ) : Prop where
  time : 0 < n
  depth : ∀ i < n, 4 ≤ stretch c n i
  scale : ∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K
  bounds : ∀ a, a ∈ frame c n ρ η → Bounds a n ε

public theorem data (k : 1 ≤ K) (e : 0 < ε) (w : 0 < η) (j : η ≤ 1/2) (m : 0 < B) :
    ∃ L : ℝ, 6000 ≤ L ∧ ∀ {c : ℂ} {n : ℕ} {A ρ : ℝ}, 0 < n →
      Scale c n ‖critical n c‖ A → (∀ a, ‖change c n a‖ ≤ ρ → Scale a n ‖critical n a‖ K) →
      Contacts.Deep c n L → reserve c n (4*η) ≤ B → Data c n ρ η K ε := by
  obtain ⟨T,C,t,y,q⟩ := thresholds k e
  let E := max (2*T) (C*B/η)
  have i : 2*T ≤ E := le_max_left _ _
  refine ⟨Real.exp E,by linarith only [i,t,Real.add_one_le_exp E],?_⟩
  intro c n A ρ a s u d z
  have f (j) (l : j < n) : E ≤ stretch c n j := stretch_ge d s l
  refine ⟨a,fun j l ↦ (show 4 ≤ E by linarith only [i,t]).trans (f j l),u,?_⟩
  rintro x ⟨b,h⟩
  have p := u _ b
  apply q a p (retain (fun _ l ↦ i.trans (f _ l)) (by linarith only [t]) j h p)
  have b' : ∀ j < n, C*B/η ≤ stretch c n j := fun j l ↦ (le_max_right _ _).trans (f j l)
  exact (mul_le_mul_of_nonneg_left (energy_le s p h) (by linarith only [y])).trans
    (margin w m b' z)

end Lift

end Test

end Bands

end
end MandelbrotArea.Periods.Renorm.Visits.QuadTransfer
