import Fiber
import MandelbrotArea.AttractingLabelPath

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

open Rim.Bridge Motion AccessPlane
variable {G H₁ H₂ Y₀ : ℂ ≃ₜ ℂ} {μ g : ℂ → ℂ} {A : OriPresDiffeo}
  {U₁ U₂ : Set ℂ} {a b : ℂ}

open Variation
variable {Z₀ : ℂ ≃ₜ ℂ}

lemma main_part (f : ℂ → ℂ) (z : ℂ) : wirtDz f z = dz (fderiv ℝ f z) := by
  rw [wirtDz,dz,div_eq_inv_mul]

lemma other_part (f : ℂ → ℂ) (z : ℂ) : wirtDbar f z = db (fderiv ℝ f z) := by
  rw [wirtDbar,db,div_eq_inv_mul]

lemma Distorted_slope (m : Distorted G) :
    ∀ᵐ z ∂volume, Slope G (Variation.ratio G) z := by
  filter_upwards [m.regular] with z i
  rw [Slope,other_part,main_part,Variation.ratio,div_mul_cancel₀ _ i]

/-- A real differential intertwining the two quadratics has invariant
complex dilatation. Only the nonzero holomorphic part at the image
is cancelled. -/
theorem invariant_ratio (c : Change G S) (m : Distorted G)
    (e : ∀ z, G (quad a z) = quad b (G z)) :
    ∀ᵐ z ∂volume, Variation.ratio G (quad a z) * conj (deriv (quad a) z) =
      Variation.ratio G z * deriv (quad a) z := by
  obtain ⟨_,_,_,k⟩ := change_bound c
  have g := k.differentiable G.continuous
  have s := Distorted_slope m
  filter_upwards [g,s,ae_quad a (g.and (s.and m.regular))] with x i t l
  obtain ⟨j,u,v⟩ := l
  have d : DifferentiableAt ℂ (quad a) x := by unfold quad;fun_prop
  have y : DifferentiableAt ℂ (quad b) (G x) := by unfold quad;fun_prop
  have h : (G : ℂ → ℂ) ∘ quad a = quad b ∘ G := funext e
  have h₁ := congrArg (fun f ↦ wirtDz f x) h
  have h₂ := congrArg (fun f ↦ wirtDbar f x) h
  obtain ⟨p,q⟩ := wirt_chain_rule (d.restrictScalars ℝ) j
  obtain ⟨r,o⟩ := wirt_chain_rule i (y.restrictScalars ℝ)
  unfold Slope at t u
  simp only [p,q,r,o,wirtDz_eq_deriv_of_differentiableAt d,
    wirtDz_eq_deriv_of_differentiableAt y,wirtDbar_eq_zero_of_differentiableAt d,
    wirtDbar_eq_zero_of_differentiableAt y,map_zero,mul_zero,zero_mul,add_zero,zero_add,t,u]
      at h₁ h₂
  rw [← main_part] at v
  apply mul_left_cancel₀ v
  linear_combination h₂ - Variation.ratio G x * h₁

lemma ratio_vanishes (d : DifferentiableAt ℂ G x) : Variation.ratio G x = 0 := by
  rw [Variation.ratio,← other_part,wirtDbar_eq_zero_of_differentiableAt d,zero_div]

lemma as_data (m : Distorted G) (u : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ G z) :
    ∃ B : BeltramiL2, B.μ = Variation.ratio G ∧ ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0 := by
  have s (z) (i : z ∉ closedBall (0:ℂ) R) := ratio_vanishes (u z i)
  obtain ⟨k,i,j,l⟩ := m.bound
  obtain ⟨B,e,_,_⟩ := beltrami_of_finite_area_support
    (Variation.measurable G).aestronglyMeasurable
    measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top.ne i j l
    (Eventually.of_forall s)
  exact ⟨B,e,e.symm ▸ s⟩

/-- Principal normalization and its pointwise equation hold for any
homeomorphism realizing the indicated Cauchy transform. -/
lemma normalized_data (B : BeltramiL2) (p : 0 < R)
    (s : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (e : ∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) :
    PrincipalOn H ∅ ∧ Tendsto (fun z ↦ H z - z) (cocompact ℂ) (𝓝 0) ∧
    (∀ᵐ z ∂volume, Slope H B.μ z) ∧
    (∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H z) := by
  have i : Renorm.filled id ∅ = ∅ := Set.eq_empty_of_forall_notMem fun _ m ↦ m 0
  have j : PrincipalOn H ∅ := by
    rw [← i]
    exact principal_solution (b:=0) B p s (fun _ m ↦ (m 0).elim)
      (fun z ↦ by rw [e,add_zero])
  have h : ∀ᵐ z ∂volume, Slope H B.μ z := by
    filter_upwards [j.1.differentiable,both_parts B p s e] with z d a
    exact a d
  obtain ⟨G,_,_,_,_,v,_,_,m,u⟩ :=
    beltrami_mrmt_bimeasurableNullHomeo B p (Eventually.of_forall s)
  have y : G = H := by ext z;rw [v,e]
  subst G
  have g : IsOpen (closedBall (0:ℂ) R)ᶜ := isClosed_closedBall.isOpen_compl
  exact ⟨j,m,h,fun x l ↦ (u _ g (Eventually.of_forall s)).differentiableAt (g.mem_nhds l)⟩

lemma reconstruct (c : Change G S) (m : Distorted G)
    (h : Tendsto (fun z ↦ G z - z) (cocompact ℂ) (𝓝 0))
    (r : 0 < R) (s : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (l : B.μ =ᵐ[volume] Variation.ratio G)
    (e : ∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) : H = G := by
  obtain ⟨a,b,j,_⟩ := normalized_data B r s e
  refine normalized_unique a c b h j ?_
  filter_upwards [l,Distorted_slope m] with z u v
  rwa [Slope,u]

/-- Integrating an invariant coefficient on the sphere in principal
normalization produces a monic centered quadratic on every slice. -/
theorem invariant_square (B : BeltramiL2) (r : 0 < R)
    (s : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (v : ∀ᵐ z ∂volume, B.μ (quad a z) * conj (deriv (quad a) z) = B.μ z * deriv (quad a) z)
    (e : ∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) :
    ∀ z, H (quad a z) = quad (H a) (H z) := by
  obtain ⟨p,i,j,k⟩ := exists_p_mul_beurlingLpBound_lt_one B.k_nonneg B.k_lt_one
  have u : DifferentiableOn ℂ (quad a) univ := by unfold quad;fun_prop
  have w := stoilow_holomorphic_conjugacy B i j r k (Eventually.of_forall s) H e
    isOpen_univ u (v.mono fun _ h _ ↦ h)
  rw [image_univ,H.surjective.range_eq,differentiableOn_univ] at w
  have f : pushed (quad a) H = quad (pushed (quad a) H 0) :=
    Normalize.entire (Φ:=H) (c:=a) w (normalized_data B r s e).2.1
      (Eventually.of_forall (push_eq _ _))
  have l (z) : H (quad a z) = quad (pushed (quad a) H 0) (H z) := by
    exact (push_eq (quad a) H z).symm.trans (congrFun f (H z))
  rw [pin_value l]
  exact l

/-- The principal solutions give a holomorphic disk through both
labels, all on the same potential level. -/
theorem path_change (c : Change G S) (m : Distorted G)
    (h : Tendsto (fun z ↦ G z - z) (cocompact ℂ) (𝓝 0))
    (r : 0 < R) (u : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ G z)
    (e : ∀ z, G (quad a z) = quad b (G z)) :
    Sink.Path a b := by
  obtain ⟨B,l,y⟩ := as_data m u
  obtain ⟨ρ,L,o,j,w,g,n⟩ := scaled_homeos B r y
  have t : (1:ℂ) ∈ ball (0:ℂ) ρ := mem_ball_zero_iff.mpr (by rwa [norm_one])
  have p (z) (i : z ∈ ball (0:ℂ) ρ) (x) (k : x ∉ closedBall (0:ℂ) R) :
      (scale B z).μ x = 0 := by rw [(scaled B j i).2,y _ k,mul_zero]
  have k (z) (i : z ∈ ball (0:ℂ) ρ) :
      ∀ x, L z (quad a x) = quad (L z a) (L z x) := by
    apply invariant_square (scale B z) r (p z i) _ (w z i)
    filter_upwards [invariant_ratio c m e] with x f
    rw [(scaled B j i).2,(scaled B j i).2,l,mul_assoc,f,mul_assoc]
  have x (z) (i : z ∈ ball (0:ℂ) ρ) :=
    (normalized_data _ r (p z i) (w z i)).1.displacement
  have a₀ := w 1 t
  rw [scale_one] at a₀
  have y₀ := reconstruct c m h r y (Eventually.of_forall fun z ↦ congrFun l z) a₀
  have i : L 1 a = b := by rw [y₀,pin_value e]
  refine ⟨ρ,fun z ↦ L z a,t,n a,g a,i,fun z l ↦ ?_⟩
  obtain ⟨_,p₀⟩ := x z l
  exact (Variation.preserves (k z l) (Variation.pin_origin (k z l)) p₀).symm

theorem rigid_change (c : Change G S) (m : Distorted G)
    (h : Tendsto (fun z ↦ G z - z) (cocompact ℂ) (𝓝 0))
    (r : 0 < R) (u : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ G z)
    (e : ∀ z, G (quad a z) = quad b (G z)) (d : a ∉ interior M ∨ b ∉ interior M) :
    a = b :=
  (path_change c m h r u e).identify d

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.invariant_ratio
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.reconstruct
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.invariant_square
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.rigid_change

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.path_change
