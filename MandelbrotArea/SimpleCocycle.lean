module

public import MandelbrotArea.SimpleArc
public import MandelbrotArea.SimpleCompare
public import MandelbrotArea.RadialSumAccessOrbit
public import MandelbrotArea.SolidLevels
import Ray.Analytic.Analytic
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Order.LeftRight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic increment of a full ray return

Compare one step on the connected accumulating set and one period on
the whole punctured local body. A single sufficiently close point of
the accumulating set identifies the two increments.
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Fan
noncomputable section

open Julia

variable {a c w l : ℂ} {d : ℕ} {g χ F : ℂ → ℂ} {A H : Set ℂ}
  {γ η : ℝ → ℂ} {B C : ℝ × ℂ → ℂ}

private def landed (c a w : ℂ) (t : ℝ) := if t = 0 then a else path c w t

private lemma landed_zero (c a w : ℂ) : landed c a w 0 = a := ite_eq_left rfl

private lemma landed_log (mc : c ∈ M) (unit : ‖w‖ = 1)
    (atZero : Tendsto (path c w) (𝓝[>] 0) (𝓝 a)) :
    ContinuousOn (landed c a w) (Icc 0 1) ∧ ∃ B, ArcLog (body c) a (landed c a w) B := by
  have ct : ContinuousOn (landed c a w) (Icc 0 1) := by
    intro t ht
    rcases ht.1.eq_or_lt with e|e
    · subst t
      apply ContinuousWithinAt.mono _ Icc_subset_Ici_self
      rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt,landed_zero]
      apply atZero.congr'
      filter_upwards [self_mem_nhdsWithin] with t p
      exact (ite_eq_right (show t ≠ 0 from (show 0 < t from p).ne')).symm
    have hc : ContinuousAt (path c w) t := (path_cont mc unit e).comp
      (continuous_const.prodMk continuous_id).continuousAt
    apply ContinuousAt.continuousWithinAt
    apply hc.congr
    filter_upwards [lt_mem_nhds e] with u p
    exact (ite_eq_right (show u ≠ 0 from (show 0 < u from p).ne')).symm
  refine ⟨ct,arc_log (body_compact mc) (Envelope.body_full c) ct (landed_zero _ _ _) ?_⟩
  intro t ht bad
  have eq := (body_iff mc).mp bad
  rw [landed,ite_eq_right ht.1.ne',path_value mc unit ht.1] at eq
  exact (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht.1)).ne eq

private lemma landed_step (mc : c ∈ M) (unit : ‖w‖ = 1) (fix : (quad c)^[d] a = a) :
    ∀ᶠ t in 𝓝[≥] (0 : ℝ),
      (quad c)^[d] (landed c a w t) = landed c a (w^(2^d:ℕ)) (2^d*t) := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with e|e
  · subst t
    rw [mul_zero,landed_zero,landed_zero,fix]
  rw [landed,ite_eq_right e.ne',landed,ite_eq_right (show 0 < (2:ℝ)^d * t by positivity).ne']
  exact path_iter mc unit e d

private lemma chart_domain (an : AnalyticAt ℂ χ a) (o : χ a = 0) (der : deriv χ a = 1)
    (b : ArcLog H a γ B) (z₀ : γ 0 = a) :
    ∃ U ∈ 𝓝 a, ContinuousOn (chartLog χ a B) ((H ∩ U) \ {a}) ∧
      ∀ z ∈ (H ∩ U) \ {a}, Complex.exp (chartLog χ a B z) = -χ z := by
  have sl : dslope χ a a ∈ Complex.slitPlane := by
    rw [dslope_same,der]
    exact Complex.one_mem_slitPlane
  have d := an.dslope (c := a)
  let U := {z | AnalyticAt ℂ (dslope χ a) z ∧ dslope χ a z ∈ Complex.slitPlane}
  have hu : U ∈ 𝓝 a :=
    d.eventually_analyticAt.and (d.continuousAt.eventually (Complex.isOpen_slitPlane.eventually_mem sl))
  let Y := (H ∩ U) \ {a}
  have lift : MapsTo (fun z ↦ (0,z)) Y (arcSet H a) := fun _ hz ↦
    ⟨⟨le_rfl,zero_le_one⟩,hz.1.1,.inr hz.2⟩
  have slope_eq (z : ℂ) (hz : z ∈ Y) : (χ a - χ z) / (a - z) = dslope χ a z := by
    rw [dslope_of_ne χ (show z ≠ a from hz.2),slope_def_field,← neg_div_neg_eq,neg_sub,neg_sub]
  refine ⟨U,hu,?_,?_⟩
  · have ds : ContinuousOn (dslope χ a) Y := fun _ hz ↦ hz.1.2.1.continuousAt.continuousWithinAt
    have cs := ds.clog fun _ hz ↦ hz.1.2.2
    have cb := b.cont.comp (continuousOn_const.prodMk continuousOn_id) lift
    apply (cb.add cs).congr
    intro z hz
    simp only [chartLog,slope_eq z hz,Pi.add_apply,comp_apply,id_eq]
  intro z hz
  have ne : (χ a - χ z) / (a - z) ≠ 0 := by
    rw [slope_eq z hz]
    exact Complex.slitPlane_ne_zero hz.1.2.2
  rw [chartLog,Complex.exp_add,Complex.exp_log ne,b.eq _ (lift hz)]
  change (γ 0 - z) * ((χ a - χ z) / (a - z)) = _
  rw [z₀,mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm (show z ≠ a from hz.2))),o,zero_sub]

private lemma chart_difference (cp : IsPreconnected A) (sub : A ⊆ H)
    (miss : a ∉ A) (acc : a ∈ closure A) (b : ArcLog H a γ B) (c : ArcLog H a η C)
    (v : γ 0 = a) (w : η 0 = a) (χ : ℂ → ℂ) :
    ∃ δ : ℂ, Complex.exp δ = 1 ∧
      ∀ z ∈ A, chartLog χ a B z - chartLog χ a C z = δ := by
  have lift : MapsTo (fun z ↦ (0,z)) A (arcSet H a) := by
    intro z hz
    exact ⟨⟨le_rfl,zero_le_one⟩,sub hz,.inr (fun e ↦ miss (e ▸ hz))⟩
  let D := fun z ↦ B (0,z) - C (0,z)
  have ct : ContinuousOn D A :=
    (b.cont.comp (continuousOn_const.prodMk continuousOn_id) lift).sub
      (c.cont.comp (continuousOn_const.prodMk continuousOn_id) lift)
  have ex (z) (hz : z ∈ A) : Complex.exp (D z) = 1 := by
    have e : Complex.exp (B (0,z)) = Complex.exp (C (0,z)) := by
      simp only [b.eq _ (lift hz),c.eq _ (lift hz),v,w]
    rw [show D z = B (0,z) - C (0,z) from rfl,Complex.exp_sub,e,
      div_self (Complex.exp_ne_zero _)]
  obtain ⟨z,hz⟩ := (mem_closure_iff_frequently.mp acc).exists
  refine ⟨D z,ex z hz,fun y hy ↦ ?_⟩
  rw [chartLog,chartLog,add_sub_add_right_eq_sub]
  exact Complex.isCoveringMap_exp.constOn_of_comp cp ct
    (fun t ht s hs ↦ Subtype.ext ((ex t ht).trans (ex s hs).symm)) hy hz

public lemma chart_power (t : Tendsto g (𝓝 a) (𝓝 a))
    (conj : ∀ᶠ z in 𝓝 a, χ (g z) = l * χ z) (n : ℕ) :
    ∀ᶠ z in 𝓝 a, χ (g^[n] z) = l^n * χ z := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,(t.iterate n).eventually conj] with z e u
    rw [iterate_succ_apply',u,e,pow_succ',mul_assoc]

private lemma increment_power {L : ℂ} (t : Tendsto g (𝓝 a) (𝓝 a))
    (inv : MapsTo g A A) (step : ∀ᶠ z in 𝓝 a, z ∈ A → F (g z) = F z + L) (n : ℕ) :
    ∀ᶠ z in 𝓝 a, z ∈ A → F (g^[n] z) = F z + n * L := by
  induction n with
  | zero => simp
  | succ n ih =>
    filter_upwards [ih,(t.iterate n).eventually step] with z e u
    intro hz
    rw [iterate_succ_apply',u (inv.iterate n hz),e hz,Nat.cast_succ,add_mul,one_mul,add_assoc]

/-- The difference of the two ray logarithms is constant on the entire
accumulating set. Use it to read the step in just the first logarithm. -/
private lemma first_increment (cp : IsPreconnected A) (sub : A ⊆ H)
    (miss : a ∉ A) (acc : a ∈ closure A) (inv : MapsTo g A A)
    (b : ArcLog H a γ B) (c : ArcLog H a η C) (v : γ 0 = a) (w : η 0 = a)
    (step : ∃ J : ℂ, Complex.exp J = l ∧ ∀ᶠ z in 𝓝 a, z ∈ H → z ≠ a →
      g z ∈ H → g z ≠ a → chartLog χ a C (g z) = chartLog χ a B z + J) :
    ∃ L : ℂ, Complex.exp L = l ∧
      ∀ᶠ z in 𝓝 a, z ∈ A → chartLog χ a B (g z) = chartLog χ a B z + L := by
  obtain ⟨J,e,u⟩ := step
  obtain ⟨δ,d,vδ⟩ := chart_difference cp sub miss acc b c v w χ
  refine ⟨J+δ,by rw [Complex.exp_add,d,e,mul_one],?_⟩
  filter_upwards [u] with z h
  intro hz
  have ne : ∀ y ∈ A, y ≠ a := fun y hy e ↦ miss (e ▸ hy)
  have eq := h (sub hz) (ne _ hz) (sub (inv hz)) (ne _ (inv hz))
  rw [← vδ _ (inv hz),eq]
  ring

/-- On the punctured local body the iterate that preserves the chosen
ray translates a single chart logarithm by the corresponding multiple
of a logarithm of the one-step multiplier. -/
public theorem cocycle {c a : ℂ} {d : ℕ} {χ : ℂ → ℂ} {A : Set ℂ}
    (mc : c ∈ M) (dp : 0 < d) (fix : (quad c)^[d] a = a)
    (rep : 1 < ‖deriv ((quad c)^[d]) a‖)
    (an : AnalyticAt ℂ χ a) (o : χ a = 0) (der : deriv χ a = 1)
    (conj : ∀ᶠ z in 𝓝 a, χ ((quad c)^[d] z) = deriv ((quad c)^[d]) a * χ z)
    (cp : IsPreconnected A) (sub : A ⊆ Julia.body c)
    (miss : a ∉ A) (acc : a ∈ closure A) (inv : MapsTo ((quad c)^[d]) A A) :
    ∃ (p : ℕ) (L : ℂ) (F : ℂ → ℂ) (U : Set ℂ), 0 < p ∧
      Complex.exp L = deriv ((quad c)^[d]) a ∧ U ∈ 𝓝 a ∧
      ContinuousOn F ((Julia.body c ∩ U) \ {a}) ∧
      (∀ z ∈ (Julia.body c ∩ U) \ {a}, Complex.exp (F z) = -χ z) ∧
      ∀ᶠ z in 𝓝 a, z ∈ Julia.body c → z ≠ a →
        F (((quad c)^[d])^[p] z) = F z + p * L := by
  let g := (quad c)^[d]
  have ha := Access.periodic_body mc dp fix
  have m : 1 < ‖mulAt c a d‖ := by rwa [(state c a d).2.deriv] at rep
  obtain ⟨w,unit,⟨p,pos,angle⟩,lim⟩ := Access.landing mc dp fix m
  obtain ⟨ct,B,b⟩ := landed_log mc unit lim
  obtain ⟨_,C,h⟩ := landed_log mc (elevated unit d) (Access.forward_ray mc fix unit lim)
  have cg : ContinuousAt g a := (iterate_entire c d a (mem_univ _)).continuousAt
  have t : Tendsto g (𝓝 a) (𝓝 a) := by simpa only [g,fix] using cg.tendsto
  have step := compare ha cg fix an der conj (pow_pos two_pos _) ct (landed_zero _ _ _)
    (landed_step mc unit fix) b h
  obtain ⟨L,e,one⟩ :=
    first_increment cp sub miss acc inv b h (landed_zero _ _ _) (landed_zero _ _ _) step
  have fixp : (quad c)^[d*p] a = a := by
    rw [iterate_mul]
    exact iterate_fixed fix p
  have ret := landed_step mc unit fixp
  rw [iterate_mul,angle] at ret
  have pow := chart_power t conj p
  obtain ⟨J,_,whole⟩ := compare ha (cg.iterate fix p) (iterate_fixed fix p)
    an der pow (pow_pos two_pos _) ct (landed_zero _ _ _) ret b b
  -- Only one orbit fragment in A is needed for the identification.
  obtain ⟨z,hz,u,v⟩ := ((mem_closure_iff_frequently.mp acc).and_eventually
    (whole.and (increment_power t inv one p))).exists
  have ne : ∀ y ∈ A, y ≠ a := fun y hy e ↦ miss (e ▸ hy)
  have x := inv.iterate p hz
  have increment : J = p * L :=
    add_left_cancel ((u (sub hz) (ne _ hz) (sub x) (ne _ x)).symm.trans (v hz))
  obtain ⟨U,hu,cont,exp⟩ := chart_domain an o der b (landed_zero _ _ _)
  refine ⟨p,L,chartLog χ a B,U,pos,e,hu,cont,exp,?_⟩
  filter_upwards [hu,whole,pow] with y hy return_eq pow_eq
  intro mem nz
  have keep : g^[p] y ∈ body c := by
    unfold g
    rw [← iterate_mul]
    exact Tip.bounded.advance mem (d*p)
  have away : g^[p] y ≠ a := by
    have ny : χ y ≠ 0 := by
      intro bad
      exact Complex.exp_ne_zero _ ((exp y ⟨⟨mem,hy⟩,nz⟩).trans (by rw [bad,neg_zero]))
    intro bad
    rw [bad,o] at pow_eq
    exact mul_ne_zero (pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans rep))) ny pow_eq.symm
  rw [← increment]
  exact return_eq mem nz keep away

end
end MandelbrotArea.Periods.Renorm.Coverage.Fan
