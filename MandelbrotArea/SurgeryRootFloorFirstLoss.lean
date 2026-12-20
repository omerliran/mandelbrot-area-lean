module

public import MandelbrotArea.SurgeryRootFloorRelativeFree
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
# A protected radius whose double has an unprotected visit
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

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

public lemma protected_small (s : c ∉ attracting) (y : ℂ) (t : ℕ) :
    ∃ R : ℝ, 0 < R ∧ Protected c y t R := by
  induction t with
  | zero => exact ⟨1,one_pos,fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
  | succ t ih =>
    obtain ⟨R,p,h⟩ := ih
    obtain ⟨r,l,⟨g,F,a⟩,_⟩ := first_circle p
      (show mulAt c c t ≠ 0 from (no_short_of_out s t).nonzero) (critical_eq t c).symm
    refine ⟨r,F.pos,?_⟩
    intro i e d
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|k
    · exact ⟨g,F,a⟩
    exact h.mono F.pos l le_rfl i k d

/-- Stop on a radius where all close visits are protected, but
doubling loses protection at some visit of the same prefix. -/
public theorem first_loss (s : c ∉ attracting) (p : 0 < R)
    (h : ¬ Protected c y t R) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ R ∧ Protected c y t r ∧
      ∃ i < t, Unprotected c y (2*r) i := by
  let a (i : ℕ) := (1/2:ℝ)^i * R
  have P (i) : 0 < a i := by unfold a; positivity
  have e : ∃ i : ℕ, Protected c y t (a i) := by
    obtain ⟨r,b,Z⟩ := protected_small s y t
    obtain ⟨i,w⟩ := exists_pow_lt_of_lt_one (div_pos b p) (show (1/2:ℝ)<1 by norm_num)
    exact ⟨i,Z.mono (P i) ((lt_div_iff₀ p).mp w).le le_rfl⟩
  have M := Nat.find_spec e
  cases u : Nat.find e with
  | zero =>
    rw [u] at M
    exact (h (by simpa [a] using M)).elim
  | succ j =>
    have v : ¬ Protected c y t (a j) := Nat.find_min e (by rw [u]; omega)
    have z : 2*a (j+1) = a j := by unfold a; rw [pow_succ]; ring
    rw [u] at M
    refine ⟨a (j+1),P _,?_,M,?_⟩
    · rw [z]
      exact mul_le_of_le_one_left p.le (pow_le_one₀ (by norm_num) (by norm_num))
    rw [z]
    by_contra f
    apply v
    intro i l d
    by_contra y
    exact f ⟨i,l,d,y⟩

end
end MandelbrotArea.Periods.Surgery.RootFloor
