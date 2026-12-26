module

public import MandelbrotArea.SlitFoldBasic
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bridging two tails at the same mark

Interpolate continuous logarithms along the open paths. The distance
from the mark is at most the larger original distance, which gives
joint continuity at the mark even for paths winding infinitely often.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {M : Set ℂ} {γ η : C(I,ℂ)} {x : ℂ}

private lemma tail_log (a : Horizontal M γ) (e : γ 0 = x) :
    ∃ L : I → ℂ, ContinuousOn L (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0:I) 1, Complex.exp (L t) = γ t - x := by
  let g : ℝ → ℂ := fun t => γ (projIcc 0 1 zero_le_one t) - x
  have c : Continuous g := (γ.continuous.comp continuous_projIcc).sub continuous_const
  have sc : IsSimplyConnected (Ioo (0:ℝ) 1) := by
    let := (convex_Ioo (0:ℝ) 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)
    unfold IsSimplyConnected
    infer_instance
  have free : 0 ∉ g '' Ioo 0 1 := by
    rintro ⟨t,ht,eq⟩
    have zero : projIcc 0 1 zero_le_one t ≠ 0 :=
      mt projIcc_eq_zero.mp (not_le.mpr ht.1)
    have one : projIcc 0 1 zero_le_one t ≠ 1 :=
      mt projIcc_eq_one.mp (not_le.mpr ht.2)
    apply a.2.2.2.2 _ zero one
    rw [show γ (projIcc 0 1 zero_le_one t) = x from sub_eq_zero.mp eq,← e]
    exact a.1
  obtain ⟨L,h,l⟩ := Complex.exists_continuousOn_eqOn_exp_comp sc isOpen_Ioo c.continuousOn free
  refine ⟨L ∘ Subtype.val,h.comp continuous_subtype_val.continuousOn (fun _ v => v),?_⟩
  intro t v
  have eq : Complex.exp (L t.val) = g t.val := l (show t.val ∈ Ioo (0:ℝ) 1 from v)
  simpa only [comp_apply,g,projIcc_val] using eq

private lemma bridge_bound (u v : ℂ) (s : I) :
    ‖Complex.exp (((1-s.val : ℝ) : ℂ)*u + (s.val : ℂ)*v)‖ ≤
      max ‖Complex.exp u‖ ‖Complex.exp v‖ := by
  rw [Complex.norm_exp,Complex.norm_exp,Complex.norm_exp,Complex.add_re,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  rcases le_total u.re v.re with a | a
  · apply le_max_of_le_right
    rw [Real.exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr s.property.2)]
  apply le_max_of_le_left
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left a s.property.1]

public theorem initial_bridge (f : M.Finite) (a : Horizontal M γ) (b' : Horizontal M η)
    (e : γ 0 = η 0) :
    ∃ v : I, 0 < v ∧ v.val < 1/2 ∧ ∃ A₀, InitialBridge M γ η v A₀ := by
  obtain ⟨L,cL,gL⟩ := tail_log a rfl
  obtain ⟨R,cR,gR⟩ := tail_log b' e.symm
  let D (t : I) := max (dist (γ t) (γ 0)) (dist (η t) (γ 0))
  have cD : Continuous D :=
    (γ.continuous.dist continuous_const).max (η.continuous.dist continuous_const)
  have zD : D 0 = 0 := by simp [D,e]
  have o : IsOpen (M \ {γ 0})ᶜ := f.sdiff.isClosed.isOpen_compl
  obtain ⟨ε,pε,free⟩ := Metric.mem_nhds_iff.mp
    (o.mem_nhds (show γ 0 ∈ (M \ {γ 0})ᶜ from fun h => h.2 rfl))
  obtain ⟨r,pr,small⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt cD (continuous_const (y := ε))).mem_nhds (show D 0 < ε by rwa [zD]))
  obtain ⟨d,pd,hd⟩ := exists_between (lt_min pr (show (0:ℝ) < 1/2 by norm_num))
  have hd' := (lt_min_iff.mp hd).2
  let v : I := ⟨d,pd.le,by linarith⟩
  have v1 : v < 1 := show d < 1 by linarith
  have inner {t : I} (u : t ≠ 0) (q : t ≤ v) : t ∈ Ioo (0:I) 1 :=
    ⟨(show 0 ≤ t from t.property.1).lt_of_ne u.symm,q.trans_lt v1⟩
  let B (z : I × I) := (((1-z.1.val : ℝ) : ℂ)*L z.2 + (z.1.val : ℂ)*R z.2)
  let A (z : I × I) := if z.2 = 0 then γ 0 else γ 0 + Complex.exp (B z)
  have endpt (s : I) : A (s,0) = γ 0 := ite_eq_left rfl
  have bound (s t : I) (q : t ≤ v) : dist (A (s,t)) (γ 0) ≤ D t := by
    by_cases u : t = 0
    · rw [u,endpt,dist_self,zD]
    have b := bridge_bound (L t) (R t) s
    rw [gL t (inner u q),gR t (inner u q)] at b
    simpa only [A,B,ite_eq_right u,dist_eq_norm,add_sub_cancel_left,D] using b
  refine ⟨v,pd,hd',A,?_,?_,?_,endpt,?_⟩
  · rintro ⟨s,t⟩ ⟨_,q⟩
    change t ≤ v at q
    by_cases u : t = 0
    · subst t
      rw [Metric.continuousWithinAt_iff']
      intro δ pδ
      have w : ∀ᶠ z : I × I in 𝓝 (s,0), D z.2 < δ :=
        ((cD.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
          (show D 0 < δ by rwa [zD]))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds w] with z hz d
      rw [endpt]
      exact (bound z.1 z.2 hz.2).trans_lt d
    have oL := cL.continuousAt (isOpen_Ioo.mem_nhds (inner u q))
    have oR := cR.continuousAt (isOpen_Ioo.mem_nhds (inner u q))
    have cB : ContinuousAt B (s,t) := by
      unfold B
      have l : ContinuousAt (fun z : I × I => L z.2) (s,t) := oL.comp continuous_snd.continuousAt
      have r : ContinuousAt (fun z : I × I => R z.2) (s,t) := oR.comp continuous_snd.continuousAt
      fun_prop
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const.add cB.cexp).congr
    filter_upwards [continuous_snd.continuousAt.eventually_ne u] with z nz
    exact (ite_eq_right nz).symm
  · intro t q
    by_cases u : t = 0
    · rw [u,endpt]
    simp [A,B,u,gL t (inner u q)]
  · intro t q
    by_cases u : t = 0
    · rw [u,endpt,e]
    simp [A,B,u,gR t (inner u q)]
  intro s t u q mem
  have near : D t < ε := by
    apply small
    rw [mem_ball]
    change dist t.val (0:ℝ) < r
    rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (show t.val ≤ d from q) (lt_min_iff.mp hd).1
  apply free (mem_ball.mpr ((bound s t q).trans_lt near))
  refine ⟨mem,?_⟩
  simp [A,u,Complex.exp_ne_zero]

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
