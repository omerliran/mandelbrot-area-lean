module

public import MandelbrotArea.SurgeryRootFloorTaper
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
# A failed visit with controlled time-weighted derivative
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

public theorem CappedFree.comparison (h : CappedFree c (critical n c) t n R)
    (s : c ∉ attracting) (p : 0 < R) (a : n ≤ 2*t) (e : i ≤ n) :
    R*timed c i ≤ (128*dist (critical i c) (critical n c) + 4*R)*timed c n := by
  have Y := close_compare s e (h.taper s p a e)
  have N : 0 < (n:ℝ)+1 := by positivity
  have G := mul_le_mul_of_nonneg_right Y N.le
  have Z : (i:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ e
  have b := mul_le_mul_of_nonneg_right Z (mul_pos p
    (Backward.regular (no_short_of_out s n) n le_rfl)).le
  unfold timed
  field_simp at G
  linarith only [G,b]


public theorem ContactFree.comparison (h : ContactFree c (critical n c) t n R)
    (s : c ∉ attracting) (p : 0 < R) (a : n ≤ 2*t) (e : i ≤ n) :
    R*timed c i ≤ (128*dist (critical i c) (critical n c) + 4*R)*timed c n :=
  CappedFree.comparison (ContactFree.capped h) s p a e

/-- Every loss of protection in the first block forces a loss at a
visit of bounded time-weighted derivative. -/
public theorem timed_loss :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n t : ℕ} {R : ℝ},
      c ∉ attracting → 0 < R → R ≤ ‖critical n c‖ →
      (∀ i < n, ‖critical n c‖ ≤ 2*‖critical i c‖) → n ≤ 2*t → t ≤ n →
      ¬ Protected c (critical n c) t R →
      ∃ i < t, Unprotected c (critical n c) R i ∧ timed c i ≤ C*timed c n := by
  obtain ⟨α,p,u,H⟩ := relative_free
  let C := (256+4*α)/α
  have l : 1 ≤ C := by
    unfold C
    rw [le_div_iff₀ p]
    linarith only [p]
  refine ⟨C,l,?_⟩
  intro c n t R s a b h z v g
  obtain ⟨r,y,r₀,F,i,q,w⟩ := first_loss s a g
  have A : ContactFree c (critical n c) t n (α*r) := H s y (r₀.trans b) h F
  have B := A.comparison s (mul_pos p y) z (q.le.trans v)
  refine ⟨i,q,w.mono r₀,?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos p y)
  have D : α*C = 256+4*α := by unfold C; field_simp
  linarith only [B,mul_le_mul_of_nonneg_right w.1.le (timed_nonneg c n),
    congrArg (fun x : ℝ ↦ x*r*timed c n) D]

end
end MandelbrotArea.Periods.Surgery.RootFloor
