module

public import MandelbrotArea.ShadowTiles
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
At the canonical real center the secant Jacobian points in the
same direction as the center Jacobian. Thus there is no ambiguity
in its projection to a real scalar.
-/

open Set Filter Function Metric MandelbrotArea.Periods MandelbrotArea.Periods.Renorm.Transverse MandelbrotArea.Schottky
open scoped Topology Real

namespace MandelbrotArea.Rigidity
noncomputable section

open Renorm Renorm.RealBounds

variable {a c : ℝ} {r : ℝ} {n i j q : ℕ} {g : ℂ → ℂ}
variable {z : ℂ} {K η : ℝ}

public lemma center_direction (h : Hit a q) :
    ∃ y : ℝ, 0 < y ∧ gain (multiplierAt a a) (q-1) =
      y * force (multiplierAt a a) (q-1) := by
  refine ⟨d a q/u a q,?_,?_⟩
  · exact div_pos_iff.mpr (by
      rcases mul_pos_iff.mp h.positive with t|t
      · exact .inl t.symm
      · exact .inr t.symm)
  · have e := div_mul_cancel₀ (d a q) (left_ne_zero_of_mul h.positive.ne')
    rw [gain_dyn,← coe_d,force_critical,← coe_u,Nat.sub_add_cancel h.pos,
      ← Complex.ofReal_mul,e]

namespace Shadow
variable (h : Shadow c q z) (w : Row c q)
include h w

public lemma ratio (b : i < q-1) :
    ∃ y : ℝ, 0 < y ∧ middle w.record.root c z i =
      y * multiplierAt w.record.root w.record.root i := by
  let a := w.record.root
  let x := Q a (i+1)
  let v := realMark c z (i+1)
  have u : 0 < v*x := h.matching w (Nat.succ_pos _) (by omega)
  have j := right_ne_zero_of_mul u.ne'
  have l : (v:ℂ) = stateAt c z i := h.coe (Nat.succ_pos _) (by omega)
  refine ⟨(x+v)/(2*x),?_,?_⟩
  · rcases mul_pos_iff.mp u with d|d
    · exact div_pos (add_pos d.2 d.1) (by have := d.2; positivity)
    · exact div_pos_of_neg_of_neg (add_neg d.2 d.1) (by linarith [d.2])
  · rw [middle,multiplierAt,show stateAt a a i = critical i a from (critical_eq _ _).symm,
      crit_Q,← l]
    change (x:ℂ) + v = _ * (2 * (x:ℂ))
    exact_mod_cast (div_mul_cancel₀ (x+v) (mul_ne_zero two_ne_zero j)).symm

public lemma ratio_gain (k : i ≤ q-1) :
    ∃ y : ℝ, 0 < y ∧ gain (middle w.record.root c z) i =
      y * gain (multiplierAt w.record.root w.record.root) i := by
  induction i with
  | zero => exact ⟨1,one_pos,by simp [gain]⟩
  | succ i ih =>
    obtain ⟨u,d,e⟩ := ih (Nat.le_of_succ_le k)
    obtain ⟨v,b,l⟩ := h.ratio w k
    exact ⟨v*u,mul_pos b d,by rw [gain,gain,l,e,Complex.ofReal_mul]; ring⟩

public theorem same_direction : ∃ y : ℝ, 0 < y ∧
    force (middle w.record.root c z) (q-1) =
      y * force (multiplierAt w.record.root w.record.root) (q-1) := by
  let a := w.record.root
  have d := sub_pos.mpr w.record.leg.lt
  obtain ⟨u,b,e⟩ := h.ratio_gain w le_rfl
  obtain ⟨v,k,l⟩ := center_direction w.record.hit
  refine ⟨u*v*(z.re-c)/(a-c),div_pos (mul_pos (mul_pos b k)
    (sub_pos.mpr (h.right w))) d,?_⟩
  have m := difference a c z (q-1)
  rw [w.record.hit.complex.1,stateAt,h.ends,e,l,sub_zero] at m
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr d.ne')
  rw [← mul_assoc,← Complex.ofReal_mul,mul_div_cancel₀ _ d.ne']
  rw [Complex.ofReal_sub,sub_eq_zero.mp m.symm]
  push_cast
  rw [h.value_real w]
  ring

public theorem response_pos : 0 < 1 + response w.record.root c z (q-1) := by
  obtain ⟨v,p,e⟩ := h.same_direction w
  obtain ⟨j,l⟩ := w.record.hit.complex
  rw [response_eq j l,e,mul_div_cancel_right₀ _ (nonvanishing j l),Complex.ofReal_re]
  linarith

end Shadow

end
end MandelbrotArea.Rigidity
