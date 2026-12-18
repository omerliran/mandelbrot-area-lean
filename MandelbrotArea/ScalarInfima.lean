module

public import MandelbrotArea.ElementaryPrimitive
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global infima of real elementary expressions

The unweighted radial sum, the full area, and the exceptional area
have simultaneous representations by two monotone C¹ functions.
All differentiations here are at finite real inputs. A global infimum
is an additional operation outside the elementary grammar.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

open Periods

/-- A globally decreasing elementary function and an elementary first derivative. -/
@[expose] public def Profile (p : ℝ → ℝ) :=
  Elementary p ∧ Antitone p ∧ ∃ v, Elementary v ∧ ∀ x, HasDerivAt p (v x) x

variable {p q g : ℝ → ℝ} {S a b : ℝ}

private lemma decreasing (h : EndValue S p g)
    (u : Elementary (fun _ ↦ a)) (w : Elementary (fun _ ↦ b)) (k : 0 ≤ b) :
    Profile (fun x ↦ a - b * p (Real.exp x)) ∧
    Tendsto (fun x ↦ a - b * p (Real.exp x)) atTop (𝓝 (a - b*S)) := by
  obtain ⟨r,e,_,m,d,t⟩ := h
  have f := Elementary.input.exp
  refine ⟨⟨u.sub (w.mul (e.comp f)),?_,?_⟩,?_⟩
  · intro x y l
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left
      (m (Real.exp_pos x).le (Real.exp_pos y).le (Real.exp_le_exp.mpr l)) k) _
  · refine ⟨_,Elementary.zero.sub (w.mul ((r.1.comp f).mul f)),fun x ↦ ?_⟩
    have h := (d _ (Real.exp_pos x)).comp x (Real.hasDerivAt_exp x)
    exact (hasDerivAt_const _ _).sub (h.const_mul b)
  · exact tendsto_const_nhds.sub ((t.comp Real.tendsto_exp_atTop).const_mul _)

public theorem profile_glb (h : Antitone p) (l : Tendsto p atTop (𝓝 S)) :
    IsGLB (range p) S := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact le_of_tendsto l ((eventually_ge_atTop x).mono fun _ g ↦ h g)
  · exact fun b hb ↦ ge_of_tendsto l (Eventually.of_forall fun x ↦ hb (mem_range_self x))

public theorem Profile.infimum (h : Profile p) (l : Tendsto p atTop (𝓝 S)) :
    (⨅ x, p x) = S := (profile_glb h.2.1 l).csInf_eq (range_nonempty _)

public theorem Profile.add_half (h : Profile p) (t : Profile q) :
    Profile (fun x ↦ p x + q x / 2) := by
  obtain ⟨a,m,f,k,u⟩ := h
  obtain ⟨b,n,g,l,v⟩ := t
  exact ⟨a.add (b.div .two (by intro; norm_num)),
    fun _ _ w ↦ add_le_add (m w) (div_le_div_of_nonneg_right (n w) (by norm_num)),
    _,k.add (l.div .two (by intro; norm_num)),fun x ↦ (u x).add ((v x).div_const _)⟩

public theorem inside_primitive :
    ∃ p g, EndValue (volume.real attracting) p g :=
  elementary_endpoint (f := fun n ↦ (Grid.selected n).card) selected_rows inside_sum

public theorem outside_primitive :
    ∃ p g, EndValue (36-volume.real M) p g :=
  elementary_endpoint (f := fun n ↦ (Grid.escaped n).card) escaped_rows outside_sum

public theorem unweighted_elementary :
    ∃ p g, EndValue (volume.real attracting) p g ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) =
        -2 * ((∫ x in Ioi (0:ℝ), g x : ℝ) : ℂ) := by
  obtain ⟨p,g,h⟩ := inside_primitive
  refine ⟨p,g,h,?_⟩
  rw [h.1.2.2.2.2,attracting_integral,unweighted_integral]

public theorem profiles :
    ∃ r m, Profile r ∧ Profile m ∧
      Tendsto r atTop (𝓝 (-2 * volume.real attracting)) ∧
      Tendsto m atTop (𝓝 (volume.real M)) := by
  obtain ⟨_,_,hi⟩ := inside_primitive
  obtain ⟨_,_,ho⟩ := outside_primitive
  have i := decreasing hi .zero .two (by norm_num)
  have o := decreasing ho (a := 36) (by simpa using Elementary.nat 36) .one zero_le_one
  exact ⟨_,_,i.1,o.1,by simpa [neg_mul] using i.2,by simpa using o.2⟩

public theorem simultaneous_infima :
    ∃ r m, Profile r ∧ Profile m ∧
      (∑' w : {z : ℂ | ‖z‖ = 1}, scaledRadial w) = ((⨅ x, r x : ℝ) : ℂ) ∧
      volume.real M = (⨅ x, m x) ∧
      volume.real exceptional = (⨅ x, m x + r x / 2) ∧
      F 1 = 1 - (⨅ x, m x) / π := by
  obtain ⟨r,m,a,b,u,v⟩ := profiles
  refine ⟨r,m,a,b,?_,(b.infimum v).symm,?_,?_⟩
  · rw [a.infimum u,unweighted_integral,← attracting_integral]
    push_cast
    ring
  · rw [(b.add_half a).infimum (v.add (u.div_const 2)),attracting,← Grid.sum_area,period_sum.tsum_eq]
    ring
  · rw [b.infimum v,area_endpoint,mul_div_cancel_left₀ _ Real.pi_pos.ne']
    ring

end
end MandelbrotArea.ArithmeticTerm
