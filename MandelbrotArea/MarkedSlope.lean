module

public import MandelbrotArea.MarkedBarrier
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The normalized divided difference at a contact of any analytic root
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

namespace Marked
open Carve

open Carve.Clearance
namespace Based
variable (h : Based a r n g)
include h

public lemma first : FirstHit a n := first_hit h.pull (mem_ball_self h.pos) h.base

public lemma at_base : transport a r n g a = r * centerDerivative a n / 2 := by
  have m := h.pull.crossing_at (k := 0) h.pos h.base (by simpa using h.first.earlier)
  simp only [Nat.zero_add,critical,deriv_id] at m
  rw [show dyn a 0 = 1 by rfl,one_mul] at m
  rw [Rigidity.transport,dslope_same,
    ((hasDerivAt_id' a).fun_sub (h.pull.ana a (mem_ball_self h.pos)).differentiableAt.hasDerivAt).deriv,
    stretching,h.base,centerDerivative,m]
  unfold dyn
  ring

public lemma at_other (c : ℂ) : (c-a)*transport a r n g c =
    r * stretching g n c ^ 2 * (c-g c) := by
  unfold Rigidity.transport
  have q := sub_smul_dslope (fun t ↦ t-g t) a c
  rw [smul_eq_mul,h.base,sub_self,sub_zero] at q
  rw [mul_left_comm,q]

public lemma transport_ana : AnalyticOnNhd ℂ (transport a r n g) (ball a r) := by
  intro z hz
  have d : AnalyticAt ℂ (fun v ↦ mulAt v (g v) n) z :=
    (NeutralCycle.an_weight n _).comp (analyticAt_id.prod (h.pull.ana z hz))
  exact (analyticAt_const.mul (d.pow 2)).mul
    ((analyticAt_id.sub (h.pull.ana z hz)).dslope)

public lemma transport_nonzero {t} (ht : t ∈ ball a r)
    (unique : g t = t → a = t) : transport a r n g t ≠ 0 := by
  by_cases e : t = a
  · rw [e,h.at_base]
    exact div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr h.pos.ne')
      (centerDerivative_ne h.first.hit h.first.earlier)) two_ne_zero
  intro d
  have l := h.at_other t
  rw [d,mul_zero] at l
  have z := unramified (fun _ l ↦ h.pull.simple_root l ht)
  have q := (mul_eq_zero.mp l.symm).resolve_left (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr h.pos.ne') (pow_ne_zero 2 z))
  exact e (unique (sub_eq_zero.mp q).symm).symm

end Based

end Marked

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
