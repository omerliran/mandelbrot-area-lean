module

public import MandelbrotArea.MixedGrowth
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Coverage by a single inequality in the marked real orbit

The two positive allowances can be set to zero. More generally
their sum, after scaling, need only grow logarithmically with
the index of the chosen level.
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

@[expose] public def ProfileCost (q : ℕ) (t k K : ℝ) :=
  0 < change q (q-1) t →
    bend q (q-1) t ≤ k * (D q (q-1) t * change q (q-1) t)^2 + K * change q (q-1) t

variable (w : Row c q)
include w

public theorem profile_bound (p : 0 ≤ k) (u : 0 ≤ K)
    (h : ∀ t ∈ Ioo c w.record.root, ProfileCost q t k K) :
    (w.record.root-c) * deriv (height q) w.record.root ≤
      128 * Real.exp (k*128 + K*(w.record.root-c)) := by
  have b := w.pos
  let g := fun x ↦ D q (q-1) x^2 * change q (q-1) x
  have e : g w.record.root = deriv (height q) w.record.root := profile_slope w.record.hit
  rw [← e]
  refine mixed (f := profile q (q-1)) (g := g) w.record.leg.lt p u
    (fun x hx ↦ profile_deriv (along w hx).exists.choose_spec (by omega))
    (fun x hx ↦ (profile_second (along w hx).exists.choose_spec
      (by omega)).continuousAt.continuousWithinAt)
    (profile_center w.record.hit) (by rw [e,w.record.hit.slope.deriv]; exact w.record.hit.positive)
    (profile_start w) ?_
  intro x hx v
  have m := h x hx (pos_of_mul_pos_right v (sq_nonneg _))
  refine ⟨_,profile_second (along w (Ioo_subset_Icc_self hx)).exists.choose_spec (by omega),?_⟩
  unfold g
  linarith [mul_le_mul_of_nonneg_left m (sq_nonneg (D q (q-1) x))]

@[expose] public def ProfileBudget (w : Row c q) (B : ℝ) :=
  ∃ k K : ℝ, 0 ≤ k ∧ 0 ≤ K ∧ k*128+K*(w.record.root-c) ≤ B ∧
    ∀ t ∈ Ioo c w.record.root, ProfileCost q t k K

public theorem profile_score {B : ℝ} (h : ProfileBudget w B) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ (256*Real.exp B)^2 := by
  obtain ⟨k,K,p,u,m,y⟩ := h
  obtain ⟨U,b,_,l⟩ := w.record.hit.component c
  refine ⟨U,b,l.trans_le (pow_le_pow_left₀ ?_ ?_ 2)⟩
  · rw [w.record.hit.slope.deriv]
    exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr w.record.leg.lt.le)
      w.record.hit.positive.le)
  · linarith [profile_bound w p u y,Real.exp_le_exp.mpr m]

omit w

public theorem profile_coverage {B : ℝ}
    (h : ∃ᶠ q in atTop, ∃ w : Row c q, ProfileBudget w B) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨f,m,v⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp h)
  choose U b y using fun i ↦ profile_score (v i).choose (v i).choose_spec
  have j : Injective U := fun i k e ↦ m.injective
    ((b i).symm.trans ((congrArg period e).trans (b k)))
  exact ⟨(v 0).choose.infinite.infinite.exceptional_mem,
    ample_of_scores U j (K := (256*Real.exp B)^2) (by positivity) fun i ↦
      (y i).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

public theorem profile_failure (h : ¬Ample (c:ℂ)) (p : 0 ≤ k) (u : 0 ≤ K) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ t ∈ Ioo c w.record.root,
      0 < change q (q-1) t ∧ k*(D q (q-1) t * change q (q-1) t)^2 +
      K/(w.record.root-c) * change q (q-1) t < bend q (q-1) t := by
  have a : ∀ᶠ q in atTop, ¬∃ w : Row c q, ProfileBudget w (k*128+K) :=
    not_frequently.mp fun y ↦ h (profile_coverage y).2
  filter_upwards [a] with q l w
  have v := sub_pos.mpr w.record.leg.lt
  by_contra! t
  exact l ⟨w,k,K/(w.record.root-c),p,div_nonneg u v.le,
    by rw [div_mul_cancel₀ _ v.ne'],t⟩

end
end MandelbrotArea.Rigidity.Segment
