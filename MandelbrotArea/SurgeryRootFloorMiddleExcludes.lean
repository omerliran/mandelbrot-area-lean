module

public import MandelbrotArea.SurgeryRootFloorTerminalLink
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
# The complementary time at a failed inverse
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- A close contact of order at least t is excluded when the
complementary visit cannot be small. Only the middle times,
omitting a block of length t at both ends, need a lower bound. -/
public lemma middle_excludes (s : c ∉ attracting) (p : 0 < r) (F : ∀ i < t, 4*r ≤ ‖critical i c‖)
    (u : 0 < μ) (v : μ ≤ 1) (a : ∀ i : ℕ, t ≤ i → i+t < n → μ*r ≤ ‖critical i c‖)
    (o : l ≤ n) (L : ‖critical k c‖ ≤ 3*r) (U : R ≤ ‖critical k c‖)
    (B : Backward.Inverse c (critical k c) c k R)
    (e : 0 < η) (y : η ≤ 1/2) (w : 144*scaleCost*η ≤ μ^2)
    (j : d ≤ η*R) (h : Hit c l k d g z) : False := by
  have f := reflected_small s h B U j y
  have b : t ≤ k := le_of_not_gt fun h ↦ by linarith only [F k h,p,L]
  have m := h.prior
  have G : μ*r ≤ ‖critical (l-k-1) c‖ := by
    rcases lt_or_ge (l-k-1) t with E|E
    · exact (mul_le_of_le_one_left p.le v).trans (by linarith only [F _ E,p])
    exact a _ E (by omega)
  have V := pow_le_pow_left₀ (by positivity) G 2
  have M := pow_le_pow_left₀ (norm_nonneg _) L 2
  have P := zero_lt_one.trans_le Span.scale_one
  have N := mul_le_mul_of_nonneg_left M (show 0 ≤ scaleCost*η by positivity)
  linarith only [V,N,f,mul_le_mul_of_nonneg_right w (sq_nonneg r)]

/-- A radius for the allowed contact, fixed independently of the
number of iterates. -/
public lemma contact_scale (u : 0 < μ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ 144*scaleCost*η ≤ μ^2 := by
  have P := zero_lt_one.trans_le Span.scale_one
  refine ⟨min (1/2) (μ^2/(144*scaleCost)),by positivity,min_le_left ..,?_⟩
  exact (le_div_iff₀' (by positivity : 0 < 144*scaleCost)).mp (min_le_right ..)

end
end MandelbrotArea.Periods.Surgery.RootFloor
