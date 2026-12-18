module

public import MandelbrotArea.RimReturnWeights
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
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# A terminal criterion allowing bounded logarithmic growth
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

/-- Positive exactly where the phase is decreasing. -/
@[expose] public def H (q i : ℕ) (t : ℝ) := 1-v q i t + 4*S q i t*(mark q i t-t)

public lemma negative (q i : ℕ) (t : ℝ) : -Y q i t = D q i t^2 * H q i t := by
  rw [Y,H];ring

public theorem origin (w : Row c q) : P q (q-1) c ≤ 128 := by
  obtain ⟨_,h,_⟩ := distinguished w
  have b : q-1 < q := by have := w.pos;omega
  have g := Radical.origin w
  rw [Radical.phase,Radical.weight_eq h b (fun j u ↦ Radical.match_pull w (u.trans b)),
    Radical.match_pull w b] at g
  exact g

public theorem mean (w : Row c q) :
    ∃ t ∈ Ioo c w.record.root, (w.record.root-c)*(-Y q (q-1) t) = P q (q-1) c := by
  have b : q-1 < q := by have := w.pos;omega
  have e (t) (p : t ∈ Icc c w.record.root) :=
    first (along w p).exists.choose_spec b
  obtain ⟨t,l,d⟩ := exists_hasDerivAt_eq_slope (P q (q-1)) (Y q (q-1))
    w.record.leg.lt (fun t p ↦ (e t p).continuousAt.continuousWithinAt)
    (fun t p ↦ e t (Ioo_subset_Icc_self p))
  rw [eq_div_iff (sub_ne_zero.mpr w.record.leg.lt.ne'),(terminal w.record.hit).1] at d
  exact ⟨t,l,by linarith only [d]⟩

/-- A single test on the terminal mark. -/
@[expose] public def Controlled (w : Row c q) (K : ℝ) :=
  ∀ t ∈ Ioo c w.record.root, 0 < H q (q-1) t →
    -2*(w.record.root-c)*E q (q-1) t ≤ K*H q (q-1) t

public theorem Controlled.bound {w : Row c q} (h : Controlled w K)
    (p : t ∈ Icc c w.record.root) :
    deriv (height q) w.record.root ≤
      Real.exp (K/(w.record.root-c)*(w.record.root-t)) * (-Y q (q-1) t) := by
  have b : q-1 < q := by have := w.pos;omega
  have e (u) (v : u ∈ Icc c w.record.root) :=
    (second (along w v).exists.choose_spec b).neg
  have r : -Y q (q-1) w.record.root = deriv (height q) w.record.root := by
    rw [(terminal w.record.hit).2,neg_neg]
  rw [← r]
  refine growth (f:=fun u ↦ -Y q (q-1) u) w.record.leg.lt
    (fun u v ↦ (e u v).continuousAt.continuousWithinAt) ?_ ?_ p
  · rw [r,w.record.hit.slope.deriv]
    exact w.record.hit.positive
  intro u v a
  rw [negative] at a
  have d := h u v (pos_of_mul_pos_right a (sq_nonneg _))
  refine ⟨_,e u (Ioo_subset_Icc_self v),?_⟩
  rw [negative,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr w.record.leg.lt)]
  linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg (D q (q-1) u))]

public theorem Controlled.slope {w : Row c q} (h : Controlled w K) (k : 0 ≤ K) :
    (w.record.root-c) * deriv (height q) w.record.root ≤ 128 * Real.exp K := by
  obtain ⟨t,l,e⟩ := mean w
  have r := sub_pos.mpr w.record.leg.lt
  have b := h.bound (Ioo_subset_Icc_self l)
  have j : 0 < deriv (height q) w.record.root := by
    rw [w.record.hit.slope.deriv]
    exact w.record.hit.positive
  have v := pos_of_mul_pos_right (j.trans_le b) (Real.exp_pos _).le
  have u : K/(w.record.root-c)*(w.record.root-t) ≤ K := by
    rw [div_mul_eq_mul_div,div_le_iff₀ r]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left l.1.le _) k
  calc
    _ ≤ (w.record.root-c)*(Real.exp K * (-Y q (q-1) t)) :=
      mul_le_mul_of_nonneg_left (b.trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr u) v.le)) r.le
    _ = P q (q-1) c * Real.exp K := by rw [← e];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (origin w) (Real.exp_pos _).le

public theorem Controlled.component {w : Row c q} (h : Controlled w K) (k : 0 ≤ K) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ (256*Real.exp K)^2 := by
  obtain ⟨U,a,_,u⟩ := w.record.hit.component c
  refine ⟨U,a,u.trans_le (pow_le_pow_left₀ ?_ (by linarith only [h.slope k]) _)⟩
  rw [w.record.hit.slope.deriv]
  exact mul_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr w.record.leg.lt.le)
    w.record.hit.positive.le)

public theorem coverage (k : 0 ≤ K)
    (p : ∃ᶠ q in atTop, ∃ w : Row c q, Controlled w K) :
    (c:ℂ) ∈ exceptional ∧ Ample (c:ℂ) := by
  obtain ⟨f,m,h⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp p)
  choose U b y using fun i ↦ (h i).choose_spec.component k
  have j : Injective U := fun i k e ↦ m.injective
    ((b i).symm.trans ((congrArg period e).trans (b k)))
  exact ⟨(h 0).choose.infinite.infinite.exceptional_mem,
    ample_of_scores U j (K:=(256*Real.exp K)^2) (by positivity) fun i ↦
      (y i).trans (le_mul_of_one_le_right (by positivity) (by simp))⟩

public theorem failure (h : ¬ Ample (c:ℂ)) (k : 0 ≤ K) :
    ∀ᶠ q in atTop, ∀ w : Row c q, ∃ t ∈ Ioo c w.record.root,
      0 < H q (q-1) t ∧ K*H q (q-1) t < -2*(w.record.root-c)*E q (q-1) t := by
  have g := not_frequently.mp (fun p ↦ h (coverage k p).2)
  filter_upwards [g] with q e
  intro w
  by_contra! p
  exact e ⟨w,p⟩

end Inverse

end
end MandelbrotArea.Rigidity.Segment
