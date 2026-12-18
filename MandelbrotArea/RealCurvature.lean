module

public import MandelbrotArea.ReturnDiskBounds
public import MandelbrotArea.SlopeScore
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Ray.Analytic.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Uniform curvature on the end of each real segment

The same dimensionless neighborhood works at all first returns,
regardless of depth, period, combinatorics, or the shape of a
quadratic-like restriction.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.RealBounds
noncomputable section

open ReturnJet
variable {c a t k : ℝ} {q : ℕ}

private lemma reflect {g : ℂ → ℂ} {f : ℝ → ℝ} (v : ∀ x : ℝ, g x = 2*f x)
    (b : AnalyticAt ℂ g t) (d : AnalyticAt ℝ f t) : deriv g t = 2*deriv f t := by
  have m := b.differentiableAt.hasDerivAt.comp_ofReal
  have h := d.differentiableAt.hasDerivAt.ofReal_comp.const_mul (2:ℂ)
  exact m.unique (h.congr_of_eventuallyEq (Eventually.of_forall v))

public lemma return_height (p : 0 < q) (t : ℝ) : J (q-1) t = 2*height q t := by
  rw [J,H,crit_Q,Nat.sub_add_cancel p,height,Complex.ofReal_mul,coe_d]

public lemma return_slope (p : 0 < q) (t : ℝ) :
    deriv (J (q-1)) t = 2*deriv (height q) t :=
  reflect (return_height p) (analytic _ _) (analytic_height _ _)

public lemma return_second (p : 0 < q) (t : ℝ) :
    deriv (deriv (J (q-1))) t = 2*deriv (deriv (height q)) t :=
  reflect (return_slope p) (analytic _ _).deriv (analytic_height _ _).deriv

namespace Hit

variable (h : Hit a q)
include h

public lemma core_center :
    ∃ b : ↑centers, b.val = (a:ℂ) ∧ index b = q-1 ∧ unitScale b = 2*deriv (height q) a := by
  let b : ↑centers := ⟨a,q-1,h.complex.1⟩
  have e : index b = q-1 := by
    rcases lt_trichotomy (index b) (q-1) with l|l|l
    · exact (h.complex.2 _ l (index_spec b).1).elim
    · exact l
    · exact ((index_spec b).2 _ l h.complex.1).elim
  refine ⟨b,rfl,e,?_⟩
  rw [unitScale,e]
  exact h.jacobian

public theorem local_bounds (b : |t-a| * deriv (height q) a ≤ 1/64) :
    deriv (height q) a / 2 ≤ deriv (height q) t ∧
    |deriv (deriv (height q)) t| ≤ 216 * (deriv (height q) t)^2 := by
  obtain ⟨u,m,i,s⟩ := h.core_center
  have l : (t:ℂ) ∈ core u := by
    rw [core_iff,m,s,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have j := ReturnJet.curvature l
  have k := gradient (core_iff.mp l)
  rw [s,i,m,← ReturnJet.first h.complex.1,return_slope h.pos,return_slope h.pos,← mul_sub,
    norm_mul,Complex.norm_two,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at k
  rw [i,return_second h.pos,return_slope h.pos,norm_mul,norm_mul,Complex.norm_two,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,sq_abs] at j
  constructor
  · linarith [(abs_le.mp (show |deriv (height q) t - deriv (height q) a| ≤
      deriv (height q) a/2 by linarith)).1]
  linarith

end Hit

end
end MandelbrotArea.Periods.Renorm.RealBounds
