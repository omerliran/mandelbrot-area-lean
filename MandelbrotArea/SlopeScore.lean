module

public import MandelbrotArea.OneSidedSlope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The normalized return and the center score

The interval length times twice the endpoint slope is exactly the
distance in units of conformal radius. A one-sided curvature bound
implies a uniform score.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace RealBounds

variable {c a k : ℝ} {q : ℕ}

public lemma analytic_Q (q : ℕ) (t : ℝ) : AnalyticAt ℝ (fun x ↦ Q x q) t := by
  induction q with
  | zero => simp only [Q_zero]; exact analyticAt_const
  | succ q h =>
    simp only [Q_next]
    exact (h.pow 2).add analyticAt_id

public lemma analytic_d (q : ℕ) (t : ℝ) : AnalyticAt ℝ (fun x ↦ d x q) t := by
  induction q with
  | zero => simp only [d]; simp [dyn,orbit]; exact analyticAt_const
  | succ q h =>
    rcases eq_or_ne q 0 with e|e
    · simp only [e]; exact analyticAt_const
    · simp only [d_next _ (Nat.pos_of_ne_zero e)]
      exact (analyticAt_const.mul (analytic_Q _ _)).mul h

public lemma analytic_height (q : ℕ) (t : ℝ) : AnalyticAt ℝ (height q) t :=
  (analytic_Q q t).mul (analytic_d q t)

public lemma Hit.jacobian (h : Hit a q) :
    ‖centerDerivative (a:ℂ) (q-1)‖ = 2*deriv (height q) a := by
  have z : centerDerivative (a:ℂ) (q-1) = ↑(2*(u a q*d a q)) := by
    rw [centerDerivative,← coe_d,← coe_u,Nat.sub_add_cancel h.pos]
    push_cast
    ring
  rw [z,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) h.positive),
    h.slope.deriv]

public theorem Hit.component (h : Hit a q) (c : ℝ) :
    ∃ U : ↑components, period U = q ∧ (central U).val = (a:ℂ) ∧
      score (c:ℂ) U = (2*((a-c)*deriv (height q) a))^2 := by
  obtain ⟨U,p,z,b⟩ := Return.component h.complex.1 h.complex.2
  refine ⟨U,p.trans (Nat.sub_add_cancel h.pos),z,?_⟩
  rw [score,z,b,h.jacobian,dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

/-- No derivative assumption is made at the endpoints or at a
stationary point. -/
@[expose] public def Curvature (k : ℝ) (q : ℕ) (t : ℝ) : Prop :=
  0 < deriv (height q) t →
    deriv (deriv (height q)) t ≤ k*(deriv (height q) t)^2

@[expose] public def budget (k : ℝ) := 2*((Real.exp (k*(86/3))-1)/k)

namespace Row
variable (r : Row c q)
include r

public lemma secant (p : 0 < k)
    (h : ∀ t ∈ Ioo c r.record.root, Curvature k q t) :
    2*((r.record.root-c)*deriv (height q) r.record.root) ≤ budget k := by
  have u := r.record.hit
  have w : 0 < deriv (height q) r.record.root := u.slope.deriv.symm ▸ u.positive
  have b := endpoint_bound r.record.leg.lt p
    (fun t ↦ (analytic_height q t).differentiableAt.hasDerivAt)
    (continuous_iff_continuousAt.mpr fun t ↦ (analytic_height q t).deriv.continuousAt)
    u.height_zero w (fun t ht v ↦ ⟨_,(analytic_height q t).deriv.differentiableAt.hasDerivAt,
      h t ht v⟩)
  have l := (r.bound (left_mem_Icc.mpr r.record.leg.lt.le)).1
  refine mul_le_mul_of_nonneg_left (b.trans (div_le_div_of_nonneg_right
    (sub_le_sub ?_ le_rfl) p.le)) (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith [mul_lt_mul_of_pos_left l p])

public theorem covered (p : 0 < k)
    (h : ∀ t ∈ Ioo c r.record.root, Curvature k q t) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ (budget k)^2 := by
  obtain ⟨U,b,_,l⟩ := r.record.hit.component c
  refine ⟨U,b,l.trans_le (pow_le_pow_left₀ ?_ (r.secant p h) 2)⟩
  rw [r.record.hit.slope.deriv]
  exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr r.record.leg.lt.le)
    r.record.hit.positive.le)

end Row

public theorem frequent_curvature (p : 0 < k)
    (h : ∃ᶠ q in atTop, ∃ r : Row c q,
      ∀ t ∈ Ioo c r.record.root, Curvature k q t) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨q,m,g⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  have s := (g 0).choose.infinite.infinite.exceptional_mem
  choose U b v using fun j ↦ (g j).choose.covered p (g j).choose_spec
  have i : Injective U := fun _ _ e ↦
    m.injective ((b _).symm.trans ((congrArg period e).trans (b _)))
  refine ⟨s,ample_of_scores U i (by positivity : (0:ℝ) < (budget k)^2 + 1) ?_⟩
  intro j
  exact (v j).trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (by simp)))

public theorem curvature_failure (u : UnboundedLevels (c:ℂ)) (h : ¬ Ample (c:ℂ))
    (p : 0 < k) :
    ∀ᶠ q in atTop, HasLevel (c:ℂ) q → ∃ t,
      Track t q ∧ height q t < 0 ∧ 0 < deriv (height q) t ∧
        k*(deriv (height q) t)^2 < deriv (deriv (height q)) t := by
  by_contra! b
  apply h (frequent_curvature (c:=c) p ?_).2
  refine b.mono ?_
  intro q v
  let r : Row c q := ⟨u,Or.inr v.1⟩
  refine ⟨r,fun t ht l ↦ ?_⟩
  have s : t ∈ Ico c r.record.root := ⟨ht.1.le,ht.2⟩
  exact v.2 t (r.along s) (r.orientation_along s) l

end RealBounds

end
end MandelbrotArea.Periods.Renorm
