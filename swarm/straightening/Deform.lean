import Connect
import MandelbrotArea.UniformizePath

open Set Filter Function MeasureTheory Metric
open scoped Topology ENNReal Real Classical

namespace MandelbrotArea.Periods.Parapuzzle.Gluing
open Renorm
open Quasiconformal.Beltrami Quasiconformal.Cauchy Quasiconformal.BeurlingLp
open Quasiconformal.HolomorphicBeltrami Quasiconformal.BeltramiHomeo
open Quasiconformal.DouadyHubbard

noncomputable section
variable {f : ℂ → ℂ} {U V S : Set ℂ} {a w : ℂ} {r R : ℝ} {h : ℂ ≃ₜ ℂ}

/-- Scaling the coefficient with its actual bound allows equality of the
data at time one by proof irrelevance. -/
def scale (B : BeltramiL2) (t : ℂ) : BeltramiL2 :=
  if l : ‖t‖ * B.k < 1 then
    { μ := fun z ↦ t * B.μ z
      measurable := B.measurable.const_mul t
      k := ‖t‖ * B.k
      k_nonneg := mul_nonneg (norm_nonneg _) B.k_nonneg
      k_lt_one := l
      ae_bound := by
        filter_upwards [B.ae_bound] with z m
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left m (norm_nonneg _)
      memLp := B.memLp.const_mul t }
  else B

lemma scale_one (B : BeltramiL2) : scale B 1 = B := by
  cases B with
  | mk μ m k p u s l =>
    simp [scale,u]

lemma scaled (B : BeltramiL2) {t : ℂ} (b : r * B.k < 1) (m : t ∈ ball 0 r) :
    (scale B t).k ≤ r * B.k ∧ ∀ z, (scale B t).μ z = t * B.μ z := by
  have v := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp m).le B.k_nonneg
  rw [scale,dite_eq_left (v.trans_lt b)]
  exact ⟨v,fun _ ↦ rfl⟩

lemma clear_zero (B : BeltramiL2) (d : ∀ z, B.μ z = 0) (x : ℂ) :
    cauchyTransform (B.solution : ℂ → ℂ) x = 0 := by
  unfold cauchyTransform
  suffices (∫ z : ℂ, (B.solution : ℂ → ℂ) z / (z - x)) = 0 by rw [this,mul_zero]
  rw [← integral_zero (α:=ℂ) (G:=ℂ) (μ:=volume)]
  apply integral_congr_ae
  filter_upwards [B.solution_ae_eq] with z eq
  rw [eq,d,zero_mul,zero_div]

lemma scaled_homeos (B : BeltramiL2) (p : 0 < R)
    (b : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0) :
    ∃ (r : ℝ) (J : ℂ → ℂ ≃ₜ ℂ), 1 < r ∧ r * B.k < 1 ∧
      (∀ t ∈ ball (0:ℂ) r, ∀ z, J t z =
        z + cauchyTransform ((scale B t).solution : ℂ → ℂ) z) ∧
      (∀ z, J 0 z = z) ∧
      (∀ z, AnalyticOnNhd ℂ (fun t ↦ J t z) (ball (0:ℂ) r)) := by
  obtain ⟨r,u,v⟩ : ∃ r : ℝ, 1 < r ∧ r * B.k < 1 := by
    have h : ContinuousAt (fun x : ℝ ↦ x * B.k) 1 := by fun_prop
    exact (eventually_mem_nhdsWithin.and ((h.eventually (gt_mem_nhds
      (show 1 * B.k < 1 by rw [one_mul];exact B.k_lt_one))).filter_mono
        (nhdsWithin_le_nhds (s:=Ioi (1:ℝ))))).exists
  have s (t) (i : t ∈ ball (0:ℂ) r) :
      ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0:ℂ) R → (scale B t).μ z = 0 :=
    Eventually.of_forall fun z l ↦ by rw [(scaled B v i).2,b _ l,mul_zero]
  have m (t) : ∃ G : ℂ ≃ₜ ℂ, t ∈ ball (0:ℂ) r → ∀ z,
      G z = z + cauchyTransform ((scale B t).solution : ℂ → ℂ) z := by
    by_cases i : t ∈ ball 0 r
    · obtain ⟨G,_,_,_,_,e,_⟩ := beltrami_mrmt_bimeasurableNullHomeo (scale B t) p (s t i)
      exact ⟨G,fun _ ↦ e⟩
    exact ⟨Homeomorph.refl _,fun k ↦ (i k).elim⟩
  choose J d using m
  have h := zero_lt_one.trans u
  refine ⟨r,J,u,v,d,?_,?_⟩
  · intro z
    have o : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self h
    rw [d _ o,clear_zero _ (fun x ↦ by rw [(scaled B v o).2,zero_mul]),add_zero]
  have a := ahlfors_bers_holomorphic_dependence isOpen_ball p
    (mul_nonneg h.le B.k_nonneg) v (scale B) (fun _ i ↦ (scaled B v i).1) s
    (Eventually.of_forall fun z ↦ (differentiable_id.mul_const (B.μ z)).differentiableOn.congr
      (fun t i ↦ (scaled B v i).2 z))
  intro z
  exact ((a z).congr (fun t i ↦ d t i z)).analyticOnNhd isOpen_ball


def pin (H : ℂ ≃ₜ ℂ) : ℂ ≃ₜ ℂ :=
  H.trans (Homeomorph.subRight (H 0))

lemma pin_eval (H : ℂ ≃ₜ ℂ) (z : ℂ) : pin H z = H z - H 0 := rfl

lemma pin_zero (H : ℂ ≃ₜ ℂ) : pin H 0 = 0 := sub_self _

def pushed (f : ℂ → ℂ) (H : ℂ ≃ₜ ℂ) (z : ℂ) := H (f (H.symm z))

lemma push_eq (f : ℂ → ℂ) (H : ℂ ≃ₜ ℂ) (z : ℂ) : pushed f H (H z) = H (f z) := by
  rw [pushed,H.symm_apply_apply]

/-- Local holomorphy on the original conjugacy neighborhood after scaling
the exterior invariant coefficient and fixing the critical point. -/
lemma local_scaled (B : BeltramiL2) (p : 0 < R)
    (b : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (u : ∀ z ∈ filled f U, B.μ z = 0)
    (o : IsOpen S) (d : AnalyticOnNhd ℂ f S)
    (v : ∀ z ∈ S, B.μ (f z) * starRingEnd ℂ (deriv f z) = B.μ z * deriv f z)
    {t : ℂ} (l : r * B.k < 1) (i : t ∈ ball 0 r)
    (e : ∀ z, h z = z + cauchyTransform ((scale B t).solution : ℂ → ℂ) z) :
    MomentDbar.PrincipalOn (pin h) (filled f U) ∧
      AnalyticOnNhd ℂ (pushed f (pin h)) (pin h '' S) := by
  have k := (scaled B l i).2
  have y (z) (m : z ∉ closedBall (0:ℂ) R) : (scale B t).μ z = 0 := by rw [k,b _ m,mul_zero]
  refine ⟨principal_solution (b:= -h 0) (scale B t) p y
    (fun z m ↦ by rw [k,u z m,mul_zero]) (fun z ↦ by rw [pin_eval,e z,sub_eq_add_neg]),?_⟩
  obtain ⟨a,m,j,q⟩ := exists_p_mul_beurlingLpBound_lt_one
    (scale B t).k_nonneg (scale B t).k_lt_one
  have A := stoilow_holomorphic_conjugacy (scale B t) m j p q (Eventually.of_forall y) h e o
    d.differentiableOn (Eventually.of_forall (fun z r₀ ↦ by
      rw [k,k,mul_assoc,v z r₀,mul_assoc]))
  have D := A.analyticOnNhd (h.isOpenMap _ o)
  rintro _ ⟨z,c,rfl⟩
  have L : pin h z + h 0 = h z := sub_add_cancel _ _
  have J : AnalyticAt ℂ (fun z ↦ z + h 0) (pin h z) := analyticAt_id.fun_add analyticAt_const
  exact ((D _ (mem_image_of_mem h c)).comp_of_eq J L).fun_sub analyticAt_const


/-- Scaling a retained invariant coefficient gives the full center line,
including both marked endpoints. -/
theorem deform (q : QuadraticLike f U V) :
    ∃ (w : ℂ) (S : Set ℂ) (r : ℝ) (H : ℂ → ℂ ≃ₜ ℂ),
      Extremal.Deformation f U w S r H := by
  obtain ⟨w,h,D,B,R,b,Φ,o,k,j,z,m,t,p,l,u,iv,a,y⟩ :=
    Quasiconformal.Straightening.retained (translate q)
  obtain ⟨r,J,h₁,g,e,e₀,v⟩ := scaled_homeos B p l
  let H := fun s ↦ pin (J s)
  have h₂ : (1:ℂ) ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (by rw [norm_one];exact h₁)
  have t₁ (x : ℂ) : J 1 x + b = h x := by rw [e 1 h₂,scale_one,a x]
  have end_eq : H 1 = h := by
    ext x
    rw [← t₁ x,show H 1 x = J 1 x - J 1 0 from rfl]
    have f₀ := (t₁ 0).trans z
    linear_combination -f₀
  have W : Principal f U w h := ⟨z,principal_solution B p l u a,m,⟨D,o,k,j,t⟩,
    image_eq q.compact k j t Φ.continuous y⟩
  have C (s) (i : s ∈ ball (0:ℂ) r) :=
    local_scaled B p l u o (q.analytic.mono j) iv g i (e _ i)
  refine ⟨w,D,r,H,h₁,o,k,j,?_,end_eq.symm ▸ W,?_,?_,fun _ _ ↦ pin_zero _,
    fun s i ↦ (C s i).1,fun s i ↦ (C s i).2⟩
  · intro x
    change J 0 x - J 0 0 = x
    rw [e₀,e₀,sub_zero]
  · rw [end_eq]
    exact t
  intro x
  exact (v x).fun_sub (v 0)

/-- On a connected original return, one inner source and target work
throughout the marked path. The original label may be specified by any
principal chart already chosen on that return. -/
theorem marked (q : QuadraticLike f U V) (d : Principal f U w h)
    (c : (0:ℂ) ∈ filled f U) :
    ∃ (S : Set ℂ) (r : ℝ) (H : ℂ → ℂ ≃ₜ ℂ) (X Y : Set ℂ),
      Extremal.Deformation f U w S r H ∧ QuadraticLike f X Y ∧
      closure Y ⊆ S ∧ filled f X = filled f U ∧
      (∀ s ∈ ball (0:ℂ) r,
        QuadraticLike (Extremal.move f (H s)) (H s '' X) (H s '' Y) ∧
        H s '' filled f U = filled (Extremal.move f (H s)) (H s '' X) ∧
        (0:ℂ) ∈ filled (Extremal.move f (H s)) (H s '' X) ∧
        ∀ (b : ℂ) (G : ℂ ≃ₜ ℂ), Principal (Extremal.move f (H s)) (H s '' X) b G → b = w) ∧
      Extremal.move f (H 0) = f ∧ EqOn (Extremal.move f (H 1)) (quad w) (H 1 '' S) := by
  obtain ⟨a,S,r,H,t⟩ := deform q
  have p := t.finish.critical.mpr c
  have l := d.critical.mpr c
  have e := Rim.Bridge.unique p l (t.finish.chart p) (d.chart l)
  subst a
  obtain ⟨X,Y,g,j,i,b⟩ := t.restrict q c
  exact ⟨S,r,H,X,Y,t,g,j,i,b,t.endpoints⟩

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.deform
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.marked
