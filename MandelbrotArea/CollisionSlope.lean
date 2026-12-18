module

public import MandelbrotArea.PowerCoordinate
import Ray.Koebe.DiskArea
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Analytic.Uniqueness
import Ray.Multibrot.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Analytic.IsolatedZeros
import Ray.Analytic.Log

/-!
# Differentiating the factored equation on its zero set

On the long branch, the excess multiplier factors as the short
displacement times minus the parameter partial times the speed of
the parameter. The short displacement has a simple zero.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods
noncomputable section

namespace NeutralCycle

variable {a : ↑centers} {c p : ℂ} {m k : ℕ} {G : ℂ → ℂ}

public lemma vertical (H : ℂ × ℂ → ℂ) (an : AnalyticAt ℂ H (c,p)) :
    HasDerivAt (fun z ↦ H (c,z)) (dz H (c,p)) p :=
  an.differentiableAt.hasFDerivAt.comp_hasDerivAt p
    ((hasDerivAt_const p c).prodMk (hasDerivAt_id' p))

public theorem dz_move (m : ℕ) (c p : ℂ) : dz (move m) (c,p) = mulAt c p m :=
  (vertical _ (an_move m (c,p))).unique (state c p m).2

public lemma excess (z : quotient m k (c,p) = 0) :
    mulAt c p (m*k) - 1 = (point c p m - p) * dz (quotient m k) (c,p) := by
  have left := (state c p (m*k)).2.fun_sub (hasDerivAt_id' p)
  have right := ((state c p m).2.fun_sub (hasDerivAt_id' p)).fun_mul
    (vertical _ (an_quotient m k (c,p)))
  have h := left.unique (right.congr_of_eventuallyEq (.of_forall (factor m k c)))
  rw [z,mul_zero,zero_add] at h
  exact h

@[expose] public def short (m : ℕ) (G : ℂ → ℂ) (z : ℂ) := point (G z) z m - z

namespace Parametrizes
variable (h : Parametrizes a c p m k G)
include h

public lemma starts : short m G p = 0 := by
  rw [short,h.base,h.exact.1,sub_self]

public lemma short_deriv : HasDerivAt (short m G) (mulAt c p m - 1) p := by
  have t := (an_move m (c,p)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq p
    (h.analytic.differentiableAt.hasDerivAt.prodMk (hasDerivAt_id' p))
    (Prod.ext h.base.symm rfl)
  rw [h.slope,← dz,dz_move] at t
  exact t.fun_sub (hasDerivAt_id' p)

public theorem formula :
    ∀ᶠ z in 𝓝 p, mulAt (G z) z (index a+1) - 1 =
      -(short m G z) * dc (quotient m k) (G z,z) * deriv G z := by
  have v : (fun z ↦ quotient m k (G z,z)) =ᶠ[𝓝 p] (fun _ ↦ 0) := h.solves
  filter_upwards [h.analytic.eventually_analyticAt,h.solves,v.eventuallyEq_nhds] with z az sz ez
  have t := (an_quotient m k (G z,z)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq z
    (az.differentiableAt.hasDerivAt.prodMk (hasDerivAt_id' z)) rfl
  have w := t.unique ((hasDerivAt_const z (0:ℂ)).congr_of_eventuallyEq ez)
  rw [split] at w
  dsimp only at w
  rw [mul_one] at w
  rw [h.divides,excess sz,show dz (quotient m k) (G z,z) =
      -(dc (quotient m k) (G z,z)*deriv G z) from eq_neg_of_add_eq_zero_right w,short]
  ring

end Parametrizes

end NeutralCycle

end
end MandelbrotArea.Periods
