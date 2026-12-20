module

public import MandelbrotArea.SurgeryRootFloorHarnackInterval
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
# A power bound for the expansion over an arbitrary interval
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

variable {N : ℕ}
public lemma expansion_pos (s : c ∉ attracting) (l : m ≤ n) :
    0 < expansion c m (n+1) := by
  rw [expansion_next c l]
  exact add_pos_of_nonneg_of_pos (expansion_nonneg ..)
    (div_pos (norm_pos_iff.mpr (no_short_of_out s n).nonzero)
      (norm_pos_iff.mpr (LocalSize.no_zero s n)))

/-- The power may be chosen in advance. It depends linearly on
the factor by which the previous disk exceeds the new root distance. -/
public theorem power_interval (h : 2 ≤ N) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c z : ℂ} {m n : ℕ} {d : ℝ},
      c ∉ attracting → ‖dyn c (m+1)‖ ≤ 1 → 0 < d → m ≤ n →
      (quad c)^[n] z = 0 → dist z c ≤ d →
      (∀ i ≤ m, ∀ x, (quad c)^[i] x = 0 → (2*N-1/2:ℝ)*d ≤ dist x c) →
      d*‖dyn c m‖/‖critical m c‖ ≤ C*(d*expansion c m (n+1))^N := by
  have a : 2 ≤ (N:ℝ) := by exact_mod_cast h
  obtain ⟨C,b,H⟩ := free_interval (by linarith only [a] : 1 < 2*(N:ℝ)-1)
    (by norm_num : (0:ℝ) < 1/2)
  refine ⟨C,b,?_⟩
  intro c z m n d s E o l Z y G
  have J := H s E o l Z y (by rw [show 2*(N:ℝ)-1+1/2=2*N-1/2 by ring];exact G)
  have r₀ := norm_pos_iff.mpr (LocalSize.no_zero s m)
  have v₀ := norm_pos_iff.mpr (no_short_of_out s m).nonzero
  have a₀ := one_pos.trans_le b
  have b₀ := expansion_pos s l
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul a₀.ne' (by positivity),Real.log_pow]
  linarith only [J]

public theorem through_start (N : ℕ) (k : 2 ≤ N) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {c : ℂ} {m : ℕ} {d : ℝ}, c ∉ attracting →
      B*‖dyn c (m+1)‖ < 1 →
      (∀ i < m, ∀ x, (quad c)^[i] x = 0 → (2*N:ℝ)*d ≤ dist x c) →
      ∀ i ≤ m, ∀ x, (quad c)^[i] x = 0 → (2*N-1/2:ℝ)*d ≤ dist x c := by
  have a : 2 ≤ (N:ℝ) := by exact_mod_cast k
  obtain ⟨B,b,H⟩ := fixed_floor (by positivity : 0 < 1/(4*(N:ℝ)))
  refine ⟨B,b,?_⟩
  intro c m d s E G i I x X
  by_contra! v
  apply E.not_ge
  refine H s ⟨i,I,X⟩ ?_
  intro j l z Z
  have p : 0 < d := pos_of_mul_pos_right (dist_nonneg.trans_lt v)
    (by linarith only [a])
  apply le_trans _ (G j l z Z)
  rw [add_mul,one_mul,one_div,inv_mul_eq_div]
  have y : dist x c/(4*(N:ℝ)) ≤ d/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [v,p]
  linarith only [y,v]

end
end MandelbrotArea.Periods.Surgery.RootFloor
