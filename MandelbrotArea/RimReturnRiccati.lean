module

public import MandelbrotArea.RimReturnStripPhase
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
# Large slopes and the second derivative of the phase
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real
namespace MandelbrotArea.Rigidity.Segment
noncomputable section

open Renorm Renorm.RealBounds GapVelocity
namespace Inverse
variable {a c t k K : ℝ} {q n i j : ℕ} {z : ℂ}

variable {b L A u : ℝ}

/-- Only large decreasing slopes near the marked center are tested. -/
@[expose] public def Test (q : ℕ) (b a K L : ℝ) :=
  ∀ t ∈ Ioo b a, L < (a-b)*D q (q-1) t^2*H q (q-1) t →
    -2*E q (q-1) t ≤ K*D q (q-1) t^2*H q (q-1) t^2

@[expose] public def threshold (K L : ℝ) := (128+L)*Real.exp (K*128)

@[expose] public def signal (q : ℕ) (b a K L t : ℝ) :=
  (a-b)*(-Y q (q-1) t)*Real.exp (K*P q (q-1) t) - threshold K L

public lemma rising {d p : ℝ} (k : 0 ≤ K) (l : 0 ≤ L) (e : p ≤ 128)
    (g : 0 < d*Real.exp (K*p) - threshold K L) : 128+L < d := by
  have x := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left e k)
  by_contra! u
  exact (sub_pos.mp g).not_ge ((mul_le_mul_of_nonneg_right u (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left x (by positivity)))

public theorem signal_deriv (s : Shadow t q z) (p : 0 < q) :
    HasDerivAt (signal q b a K L)
      ((a-b)*D q (q-1) t^2*Real.exp (K*P q (q-1) t)*
        (-2*E q (q-1) t-K*D q (q-1) t^2*H q (q-1) t^2)) t := by
  have e : q-1 < q := by omega
  have f := ((first s e).const_mul K).exp
  have g := (((second s e).neg.const_mul (a-b)).fun_mul f).sub_const (threshold K L)
  refine g.congr_deriv ?_
  rw [Pi.neg_apply,negative,← neg_neg (Y q (q-1) t),negative]
  ring

public lemma signal_positive (w : Row c q) (e : t ∈ Icc c w.record.root)
    (k : 0 ≤ K) (l : 0 ≤ L) (u : 0 < signal q b w.record.root K L t) :
    128+L < (w.record.root-b)*D q (q-1) t^2 * H q (q-1) t := by
  rw [signal,negative,← mul_assoc (w.record.root-b)] at u
  exact rising k l (bound w e).2 u

public lemma start_signal (w : Row c q) (e : b ∈ Ico c w.record.root)
    (k : 0 ≤ K) (l : 0 ≤ L) :
    ∃ t ∈ Ioo b w.record.root, signal q b w.record.root K L t ≤ 0 := by
  have p := w.pos
  have s (t) (v : t ∈ Icc b w.record.root) :=
    first (along w (Icc_subset_Icc e.1 le_rfl v)).exists.choose_spec
      (i:=q-1) (by omega)
  obtain ⟨t,u,d⟩ := exists_hasDerivAt_eq_slope (P q (q-1)) (Y q (q-1))
    e.2 (fun t v ↦ (s t v).continuousAt.continuousWithinAt)
    (fun t v ↦ s t (Ioo_subset_Icc_self v))
  refine ⟨t,u,?_⟩
  by_contra! f
  have r := signal_positive w ⟨e.1.trans u.1.le,u.2.le⟩ k l f
  rw [mul_assoc,← negative] at r
  rw [eq_div_iff (sub_ne_zero.mpr e.2.ne'),(terminal w.record.hit).1] at d
  linarith only [d,r,l,(bound w (Ico_subset_Icc_self e)).2]


public theorem Test.endpoint (w : Row c q) (e : b ∈ Ico c w.record.root)
    (k : 0 ≤ K) (l : 0 ≤ L) (s : Test q b w.record.root K L) :
    (w.record.root-b)*deriv (height q) w.record.root ≤ threshold K L := by
  obtain ⟨u,p,y⟩ := start_signal w e k l
  let F := signal q b w.record.root K L
  have r : F w.record.root = (w.record.root-b)*deriv (height q) w.record.root -
      threshold K L := by
    simp [F,signal,(terminal w.record.hit).1,(terminal w.record.hit).2]
  by_contra! h
  have a : 0 < F w.record.root := r.trans_gt (sub_pos.mpr h)
  have d (t) (g : t ∈ Icc b w.record.root) :=
    signal_deriv (along w (Icc_subset_Icc e.1 le_rfl g)).exists.choose_spec
      (b:=b) (a:=w.record.root) (K:=K) (L:=L) w.pos
  have j : F w.record.root ≤ Real.exp (0*(w.record.root-u))*F u := by
    refine growth e.2 (fun t g ↦ (d _ g).continuousAt.continuousWithinAt) a ?_
      (Ioo_subset_Icc_self p)
    intro t g z
    have m := signal_positive w ⟨e.1.trans g.1.le,g.2.le⟩ k l z
    have q₁ := s t g (by linarith only [m])
    refine ⟨_,d t (Ioo_subset_Icc_self g),?_⟩
    rw [zero_mul]
    have o := sub_nonneg.mpr e.2.le
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr q₁)
  exact (a.trans_le j).not_ge (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le y)

public theorem Test.score (w : Row c q) (e : b ∈ Ico c w.record.root)
    (k : 0 ≤ K) (l : 0 ≤ L) (s : Test q b w.record.root K L)
    (u : w.record.root-c ≤ A*(w.record.root-b)) (v : 0 < A) :
    ∃ U : ↑components, period U = q ∧ score (c:ℂ) U ≤ (2*(A*threshold K L))^2 := by
  obtain ⟨U,a,_,x⟩ := w.record.hit.component c
  have y : 0 < deriv (height q) w.record.root := by
    rw [w.record.hit.slope.deriv]
    exact w.record.hit.positive
  refine ⟨U,a,x.trans_le (pow_le_pow_left₀ (by have := sub_pos.mpr w.record.leg.lt;positivity)
    ?_ _)⟩
  linarith only [mul_le_mul_of_nonneg_left (s.endpoint w e k l) v.le,
    mul_le_mul_of_nonneg_right u y.le]

end Inverse

end
end MandelbrotArea.Rigidity.Segment
