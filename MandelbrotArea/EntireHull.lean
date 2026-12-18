module

public import MandelbrotArea.JuliaIntersection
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Filling holes using bounds on entire functions

A difference quotient at an arbitrary external point gives a local
bound on the norm of evaluation. Applying this bound to powers
removes the multiplicative constant.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}

/-- The hull cut out by inequalities for entire functions. -/
@[expose] public def solid (S : Set ℂ) : Set ℂ :=
  {x | ∀ f : ℂ → ℂ, Differentiable ℂ f → ∀ M : ℝ, 0 ≤ M →
    (∀ z ∈ S, ‖f z‖ ≤ M) → ‖f x‖ ≤ M}

public lemma subset (S : Set ℂ) : S ⊆ solid S := fun _ a _ _ _ _ h ↦ h _ a

public lemma mono (h : A ⊆ B) : solid A ⊆ solid B :=
  fun _ x f k M u m ↦ x f k M u fun z a ↦ m z (h a)

public lemma image (h : Differentiable ℂ f) (m : MapsTo f A B) :
    MapsTo f (solid A) (solid B) :=
  fun _ x _ k M u a ↦ x _ (k.comp h) M u fun _ b ↦ a _ (m b)

public lemma closed (S : Set ℂ) : IsClosed (solid S) := by
  rw [← closure_subset_iff_isClosed]
  intro x a f k M u h
  exact closure_minimal (show solid S ⊆ {z | ‖f z‖ ≤ M} from fun _ v ↦ v f k M u h)
    (isClosed_le k.continuous.norm continuous_const) a

public lemma bounded (a : Bornology.IsBounded S) : Bornology.IsBounded (solid S) := by
  obtain ⟨r,h⟩ := a.subset_closedBall (0:ℂ)
  refine (isBounded_closedBall (x:=(0:ℂ)) (r:=|r|)).subset fun x hx ↦ ?_
  exact mem_closedBall_zero_iff.mpr (hx id differentiable_id |r| (abs_nonneg _)
    (fun z m ↦ (mem_closedBall_zero_iff.mp (h m)).trans (le_abs_self _)))

public lemma compact (a : IsCompact S) : IsCompact (solid S) :=
  (isCompact_iff_isClosed_bounded).mpr ⟨closed _,bounded a.isBounded⟩

public lemma slope_norm (f : ℂ → ℂ) (x z : ℂ) :
    ‖dslope f x z‖ * dist z x = ‖f z - f x‖ := by
  rw [← sub_smul_dslope,norm_smul,dist_eq_norm,mul_comm]

public lemma local_bound (a : x ∈ solid S) (h : ∀ z ∈ S, r ≤ dist z x) (p : 0 < r)
    (u : dist y x ≤ r/4) (k : Differentiable ℂ f)
    (b : 0 ≤ M) (m : ∀ z ∈ S, ‖f z‖ ≤ M) : ‖f y‖ ≤ 2*M := by
  have l := a f k M b m
  have w : Differentiable ℂ (dslope f y) :=
    fun z ↦ (k.analyticAt z).dslope.differentiableAt
  have t : ‖dslope f y x‖ ≤ (M + ‖f y‖)/(3*r/4) := by
    apply a _ w _ (by positivity)
    intro z v
    rw [le_div_iff₀ (by positivity)]
    apply le_trans (b:= ‖dslope f y z‖ * dist z y)
    · exact mul_le_mul_of_nonneg_left (by linarith [h z v,dist_triangle z y x]) (norm_nonneg _)
    rw [slope_norm]
    exact (norm_sub_le _ _).trans (add_le_add (m _ v) le_rfl)
  have j := mul_le_mul t (show dist x y ≤ r/4 by rwa [dist_comm]) dist_nonneg (by positivity)
  rw [slope_norm,show (M+‖f y‖)/(3*r/4)*(r/4) = (M+‖f y‖)/3 by field_simp] at j
  linarith [norm_sub_norm_le (f y) (f x),norm_sub_rev (f y) (f x)]

public lemma room (a : x ∈ solid S) (s : IsClosed S) (e : x ∉ S) :
    x ∈ interior (solid S) := by
  obtain ⟨r,p,h⟩ := Metric.mem_nhds_iff.mp (s.isOpen_compl.mem_nhds e)
  have u (z) (v : z ∈ S) : r ≤ dist z x := not_lt.mp (fun t ↦ h (mem_ball.mpr t) v)
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (ball_mem_nhds x (show 0 < r/4 by positivity))
    (fun y k f d M b m ↦ ?_)
  have t (n : ℕ) : ‖f y‖^n ≤ 2*M^n := by
    rw [← norm_pow]
    refine local_bound (f:=fun w ↦ f w ^ n) a u p (mem_ball.mp k).le (d.pow n) (by positivity) ?_
    intro z v
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (m _ v) _
  rcases b.eq_or_lt with l|l
  · simpa [← l] using t 1
  by_contra! g
  obtain ⟨n,w⟩ := pow_unbounded_of_one_lt 2 ((one_lt_div l).mpr g)
  rw [div_pow,lt_div_iff₀ (by positivity)] at w
  exact w.not_ge (t _)

public lemma rim (a : IsClosed S) : frontier (solid S) ⊆ S := by
  rintro x ⟨h,k⟩
  rw [(closed S).closure_eq] at h
  exact by_contra fun e ↦ k (room h a e)

end
end MandelbrotArea.Periods.Renorm.Envelope
