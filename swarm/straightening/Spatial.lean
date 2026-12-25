import Fixed
import MandelbrotArea.WeakSpatialIdentify

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Parapuzzle.Gluing
open Renorm Corridor Seam Normalize
open Quasiconformal.DouadyHubbard Quasiconformal.SmoothBeltrami
open Quasiconformal.SmoothAnnulusDiffeo
open Quasiconformal.Beltrami Quasiconformal.Cauchy Quasiconformal.BeurlingLp
open Quasiconformal.HolomorphicBeltrami Quasiconformal.BeltramiHomeo
open Quasiconformal.Straightening

noncomputable section
variable {f : ℂ → ℂ} {U V S T W : Set ℂ} {p t : ℂ × ℂ} {D : Set (ℂ × ℂ)}
  {P Δ : ℂ × ℂ → ℂ → ℂ} {Φ Ψ : OriPresDiffeo}
variable {w : ℂ} {H : ℂ ≃ₜ ℂ} {R k : ℝ} {B : BeltramiL2}

variable {X Y J : ℂ × ℂ → OriPresDiffeo} {q : ℂ × ℂ} {x : ℂ}
open DiskIndex

open Drive

open Quasiconformal.LusinMorrey MomentDbar Spatial


lemma transforms {v : L2C} {s : ℝ} (p : 2 < s) (r : 0 < R)
    (l : MemLp (v : ℂ → ℂ) (ENNReal.ofReal s) volume)
    (u : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → v z = 0) :
    Weak (cauchyTransform (v : ℂ → ℂ)) (beurlingEquiv v : ℂ → ℂ) := by
  intro φ a k
  have h : (fun z ↦ schwartzDz (k.toSchwartzMap a) z) = part φ := by
    funext z
    change (2:ℂ)⁻¹ * (fderiv ℝ φ z 1 - Complex.I * fderiv ℝ φ z Complex.I) =
      (fderiv ℝ φ z 1 - Complex.I * fderiv ℝ φ z Complex.I)/2
    rw [div_eq_inv_mul]
  have m := cauchyTransform_weakDz p r l u (k.toSchwartzMap a)
  have b : ⇑(schwartzDz (k.toSchwartzMap a)) = part φ := h
  rw [b] at m
  exact m

lemma both_parts (B : BeltramiL2) (r : 0 < R)
    (e : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (w : ∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) :
    ∀ᵐ z ∂volume, DifferentiableAt ℝ H z →
      wirtDbar H z = B.μ z * wirtDz H z := by
  obtain ⟨s,p,_,_,l⟩ := beltrami_solution_exists_memLp_gt_two B
    measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top.ne
    (Eventually.of_forall e)
  have u : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → B.solution z = 0 := by
    filter_upwards [B.solution_ae_eq] with z i m
    rw [i,e z m,zero_mul]
  have a := supported_integrable (R:=R) (Lp.memLp B.solution) u
  let F := cauchyTransform (B.solution : ℂ → ℂ)
  have b : F = fun z ↦ H z - z := by funext z;rw [w,add_sub_cancel_left]
  have c : Continuous F := by rw [b];exact H.continuous.sub continuous_id
  have h := Spatial.identify (transforms p r l u) c
    ((Lp.memLp (beurlingEquiv B.solution)).locallyIntegrable (by norm_num))
  filter_upwards [h,transform_db a p l c,B.solution_ae_eq] with z i j m d
  have g : DifferentiableAt ℝ F z := by rw [b];exact d.sub differentiableAt_id
  have v : db (fderiv ℝ F z) = B.solution z := j _ g.hasFDerivAt
  have y : dz (fderiv ℝ F z) = beurlingCLM B.solution z := i _ g.hasFDerivAt
  have t : fderiv ℝ H z = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ F z :=
    (show HasFDerivAt H (ContinuousLinearMap.id ℝ ℂ + fderiv ℝ F z) z from
      ((hasFDerivAt_id (𝕜:=ℝ) z).add g.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall w)).fderiv
  have o : wirtDz H z = 1 + dz (fderiv ℝ F z) := by
    simp only [wirtDz,t,add_apply,ContinuousLinearMap.id_apply,dz]
    linear_combination - (1/2:ℂ) * Complex.I_mul_I
  have q : wirtDbar H z = db (fderiv ℝ F z) := by
    simp only [wirtDbar,t,add_apply,ContinuousLinearMap.id_apply,db]
    linear_combination (1/2:ℂ) * Complex.I_mul_I
  rw [o,q,v,y]
  exact m


open Rim.Bridge Motion
variable {G : ℂ ≃ₜ ℂ} {μ : ℂ → ℂ}

/-- A differential of an arbitrary real-differentiable solution. -/
def Slope (f : ℂ → ℂ) (μ : ℂ → ℂ) (x : ℂ) :=
  wirtDbar f x = μ x * wirtDz f x

lemma same_slope (z : ℂ)
    (h : DifferentiableAt ℝ H.symm z)
    (a : DifferentiableAt ℝ H (H.symm z)) (b : DifferentiableAt ℝ G (H.symm z))
    (c : Slope H μ (H.symm z)) (d : Slope G μ (H.symm z)) :
    DifferentiableAt ℂ (H.symm.trans G) z := by
  have e : (H : ℂ → ℂ) ∘ H.symm = id := by funext x;exact H.apply_symm_apply x
  have v := wirtDz_comp a h
  have u := wirtDbar_comp a h
  unfold Slope at c d
  rw [e,c,wirtDz_of_differentiableAt_complex differentiableAt_id,deriv_id] at v
  rw [e,c,wirtDbar_of_differentiableAt_complex differentiableAt_id] at u
  have n : wirtDz H (H.symm z) ≠ 0 := by
    intro m
    simp [m] at v
  have i : wirtDbar H.symm z + μ (H.symm z) * conj (wirtDz H.symm z) = 0 := by
    apply mul_left_cancel₀ n
    linear_combination -u
  change DifferentiableAt ℂ ((G : ℂ → ℂ) ∘ H.symm) z
  apply differentiableAt_complex_iff_wirtDbar_zero.mpr
  refine ⟨b.comp z h,?_⟩
  rw [wirtDbar_comp b h,d]
  linear_combination wirtDz G (H.symm z) * i

lemma change_bound (e : Change G S) :
    ∃ (m : Measure ℂ) (C : ℝ), IsLocallyFiniteMeasure m ∧ SquareBound G m C := by
  obtain ⟨A,p,i⟩ := e.scaled 1 (le_refl _)
  exact bound_of_triples ⟨A,one_pos.trans_le p,fun x y z l ↦ i x y z (by rwa [one_mul])⟩

theorem normalized_unique (c : PrincipalOn H T) (g : Change G S)
    (m : Tendsto (fun z ↦ H z - z) (cocompact ℂ) (𝓝 0))
    (n : Tendsto (fun z ↦ G z - z) (cocompact ℂ) (𝓝 0))
    (h : ∀ᵐ z ∂volume, Slope H μ z) (a : ∀ᵐ z ∂volume, Slope G μ z) :
    H = G := by
  have b : Change H.symm ∅ := reverse c.1 c.displacement
    (S:=∅) (Eventually.of_forall fun _ k ↦ k.elim) (by simp)
  have d := b.trans g (fun _ e ↦ e.elim)
  obtain ⟨m₀,C,j,k⟩ := change_bound d
  obtain ⟨m₁,C₁,j₁,k₁⟩ := change_bound g
  have i : ∀ᵐ z ∂volume, DifferentiableAt ℂ (H.symm.trans G) z := by
    filter_upwards [c.1.symm.differentiable,b.pulls _ c.1.differentiable,
      b.pulls _ (k₁.differentiable G.continuous),b.pulls _ h,b.pulls _ a] with z s u v x y
    exact same_slope z s u v x y
  obtain ⟨_,o⟩ := d.bounded
  have e (z x : ℂ) : G z - H z = G x - H x := by
    simpa only [Homeomorph.trans_apply,Homeomorph.symm_apply_apply] using
      k.translation o i (H z) (H x)
  ext z
  have t : Tendsto (fun x ↦ G x - H x) (cocompact ℂ) (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right,sub_zero] using n.sub m
  have q : G z - H z = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr (e z)) t
  exact (sub_eq_zero.mp q).symm

lemma Source.slope (d : Source f U S Φ H R) (r : 0 < R) :
    ∀ᵐ z ∂volume, Slope H (pull f S Φ) z := by
  obtain ⟨B,e,l,j⟩ := d.solution
  rw [← e]
  filter_upwards [d.principal.1.differentiable,both_parts B r l j] with z m h
  exact h m

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.both_parts
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.normalized_unique
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.Source.slope
