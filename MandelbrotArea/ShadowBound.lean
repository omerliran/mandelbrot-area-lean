module

public import MandelbrotArea.ShadowControl
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Topology.Homotopy.Contractible

/-!
The first critical interval has length p², where p
is the return distance. The two ends cannot both be close to
a preimage of zero. Their cross-ratio comparisons control
the phase quantity by an absolute constant.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {x : ℂ} {A B z : ℝ}

lemma comparison {d p y : ℝ} (pd : 0 ≤ d) (pp : 0 < p) (w : |y| ≤ p)
    (k : ∀ z : ℝ, z = -(23/20*p) ∨ z = 23/20*p → Controls d 0 y z) : d ≤ 8*p := by
  obtain ⟨z,hz,e,u⟩ : ∃ z : ℝ, (z = -(23/20*p) ∨ z = 23/20*p) ∧
      0 ≤ (0-y)*(y-z) ∧ 3/20*p ≤ |y-z| := by
    rcases le_total 0 y with h|h
    · have a := (abs_le.mp w).2
      refine ⟨_,Or.inr rfl,mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),?_⟩
      exact (le_abs.mpr (Or.inr (by linarith)))
    · have a := (abs_le.mp w).1
      refine ⟨_,Or.inl rfl,mul_nonneg (by linarith) (by linarith),?_⟩
      exact (le_abs.mpr (Or.inl (by linarith)))
  have t := (mul_le_mul_of_nonneg_left u pd).trans ((k z hz).1 e)
  rw [zero_sub,zero_sub,abs_neg,abs_neg,show |z| = 23/20*p from by
    rcases hz with rfl|rfl <;> norm_num [abs_of_pos pp]] at t
  apply le_of_mul_le_mul_right _ pp
  linarith [mul_le_mul_of_nonneg_right w pp.le,sq_nonneg p]

namespace Shadow
variable (h : Shadow c q x) (w : Row c q)
include h w

public theorem endpoint (t : j = 0 ∨ j = q) :
    realWeight c x q * |x.re-Q c (1+j)| ≤ 8*|Q c q| := by
  have r := w.track
  have b := r.symmetric (by norm_num : (1:ℝ) < 23/20) (fun _ ↦ w.padded)
  have l : |Q c (q+j)| ≤ |Q c q| := by
    rcases t with rfl|rfl
    · exact le_rfl
    · exact r.closer.le
  refine comparison (by unfold realWeight; positivity) (abs_pos.mpr r.nonzero) l ?_
  intro z hz
  have v := h.control r w.pos le_rfl b hz t
  rwa [realMark,h.ends,Complex.zero_re] at v

public theorem scale : realWeight c x q * |Q c q| ≤ 16 := by
  have d := h.endpoint w (j := 0) (Or.inl rfl)
  have e := h.endpoint w (j := q) (Or.inr rfl)
  have p := abs_pos.mpr w.track.nonzero
  have l : 0 ≤ realWeight c x q := norm_nonneg _
  have m : |Q c q|^2 ≤ |x.re-Q c (1+0)| + |x.re-Q c (1+q)| := by
    rw [← start_width, width_eq]
    have a := abs_sub_le (Q c 1) x.re (Q c (1+q))
    rwa [abs_sub_comm (Q c 1) x.re] at a
  apply le_of_mul_le_mul_right _ p
  linarith [mul_le_mul_of_nonneg_left m l]

public theorem phase : phaseValue c (q-1) x ≤ 128 := by
  have d := h.endpoint w (j := 0) (Or.inl rfl)
  have f := h.scale w
  have l : 0 ≤ realWeight c x q := norm_nonneg _
  have m1 : ‖(c:ℂ) - x‖ = |x.re-Q c (1+0)| := by
    have u : (x.re:ℂ) = x := h.coe one_pos w.pos
    have s : Q c (1+0) = c := by simp [Q,quad]
    rw [norm_sub_rev,← u,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,s,
      Complex.ofReal_re]
  rw [phaseValue,m1]
  change realWeight c x q ^ 2 * _ ≤ _
  linarith [mul_le_mul_of_nonneg_left d l]

end Shadow

end
end MandelbrotArea.Rigidity
