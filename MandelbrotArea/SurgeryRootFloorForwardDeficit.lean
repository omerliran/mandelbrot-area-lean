module

public import MandelbrotArea.SurgeryRootFloorWideInterval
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
# The derivative sum over a drop, with no record assumption
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


open FlightPressure.Chart.Plane.Exchange.Duration.Duo.Revisit
variable {G ρ : ℝ}


variable {W U V : ℝ}


open Rescaling Rescaling.Span Punctures.Preimages
open Rescaling.Growth
variable {ι : ℝ}


open Ramified.Landing.FullPull.Gap
open Punctures.Contacts
variable {Q : ℝ} {v : ℂ} {U₀ : ℕ → ℂ → ℂ}

variable {H b α β γ : ℝ}

variable {l q p : ℕ}

/-- Sum of the magnitudes of the forward derivatives after each
index of the interval. -/
@[expose] public def forward (c : ℂ) (m n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico m (n+1), ‖dyn c (i+1)‖

public lemma forward_first (c : ℂ) (l : m ≤ n) :
    ‖dyn c (m+1)‖ ≤ forward c m n :=
  Finset.single_le_sum (f:=fun i ↦ ‖dyn c (i+1)‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_Ico.mpr ⟨le_rfl,Nat.lt_succ_of_le l⟩)

public lemma forward_pos (s : c ∉ attracting) (l : m ≤ n) :
    0 < forward c m n :=
  (norm_pos_iff.mpr (no_short_of_out s (m+1)).nonzero).trans_le (forward_first _ l)

public lemma forward_mono (c : ℂ) (m : ℕ) (l : j ≤ n) :
    forward c m j ≤ forward c m n := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ norm_nonneg _)
  intro i v
  rw [Finset.mem_Ico] at v ⊢
  omega

public lemma relative_forward (s : c ∉ attracting) (b : scaleCost ≤ B)
    (u : ∀ x ∈ zeros c n, d ≤ dist x c) (l : m ≤ n) :
    d*expansion c m (n+1) ≤ B*forward c m n := by
  have M : 2*d*expansion c m (n+1) ≤ scaleCost*forward c m n := relative_expansion s u
  have X := forward_pos s l
  linarith only [M,mul_le_mul_of_nonneg_right b X.le,
    mul_nonneg (zero_le_one.trans scale_one) X.le]

/-- Remove the terminal derivative restriction using the first-step
estimate. The constant has no dependence on T or the interval length. -/
public theorem forward_deficit :
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ {c z : ℂ} {m n : ℕ} {d T : ℝ},
      c ∉ attracting → 0 < d → 1 < T → m ≤ n → (quad c)^[n] z = 0 →
      dist z c ≤ d → (∀ x ∈ zeros c n, d ≤ dist x c) →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → 4*T*d ≤ dist x c) →
      B*forward c m n < 1 →
      (T+1)*(-Real.log (B*forward c m n)) ≤
        2*(Real.log C-Real.log (T*d*‖dyn c m‖/‖critical m c‖)) := by
  obtain ⟨A,a,H⟩ := first_step
  obtain ⟨C,b,G⟩ := wide_interval
  let B := max A scaleCost
  have J : 1 ≤ B := a.trans (le_max_left _ _)
  refine ⟨B,C,J,b,?_⟩
  intro c z m n d T s o t l Z y Y W L₀
  have F := forward_first c l
  have P : A*‖dyn c (m+1)‖ < 1 :=
    (mul_le_mul (le_max_left A scaleCost) F (norm_nonneg _) (zero_le_one.trans J)).trans_lt L₀
  have U₀ : ‖dyn c (m+1)‖ ≤ 1 :=
    (le_mul_of_one_le_left (norm_nonneg _) a).trans P.le
  have V := G s U₀ o t l Z y (H s o t P W)
  exact le_trans (mul_le_mul_of_nonneg_left (neg_le_neg (Real.log_le_log
    (mul_pos o (expansion_pos s l)) (relative_forward s (le_max_right A _) Y l)))
    (by linarith only [t])) V

end
end MandelbrotArea.Periods.Surgery.RootFloor
