import Solve
import MandelbrotArea.FixedMotionJet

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


/-- Equation for a change between two smooth frames, evaluated in
their common source coordinate. -/
lemma ratio (A C : OriPresDiffeo) (z : ℂ) :
    conj (wirtDz C z) * wirtDz A z - conj (wirtDbar C z) * wirtDbar A z ≠ 0 ∧
    beltramiOfDiffeo (A.comp (inverse C)) (C z) =
      (wirtDz C z * wirtDbar A z - wirtDbar C z * wirtDz A z) /
      (conj (wirtDz C z) * wirtDz A z - conj (wirtDbar C z) * wirtDbar A z) := by
  let L := A.comp (inverse C)
  have e : (L : ℂ → ℂ) ∘ (C : ℂ → ℂ) = A := by
    funext v
    change A (C.toHomeomorph.symm (C v)) = A v
    rw [C.toHomeomorph.symm_apply_apply]
  have u := L.contDiff_one.differentiable one_ne_zero (C z)
  have v := C.contDiff_one.differentiable one_ne_zero z
  have a := wirtDz_comp u v
  have b := wirtDbar_comp u v
  rw [e] at a b
  have d := C.det_pos z
  change 0 < (fderiv ℝ (C : ℂ → ℂ) z).toLinearMap.det at d
  rw [wirt_jacobian_det] at d
  have j : conj (wirtDz C z) * wirtDz C z - conj (wirtDbar C z) * wirtDbar C z ≠ 0 := by
    rw [mul_comm,Complex.mul_conj,mul_comm (conj _),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,← Complex.ofReal_sub]
    exact_mod_cast d.ne'
  have h := wirtDz_ne_zero_of_diffeo L (C z)
  have i : conj (wirtDz C z) * wirtDz A z - conj (wirtDbar C z) * wirtDbar A z ≠ 0 := by
    convert mul_ne_zero h j using 1
    rw [a,b];ring
  refine ⟨i,?_⟩
  apply (div_eq_div_iff h i).mpr
  rw [a,b]
  ring


abbrev Vary (X : ℂ × ℂ → OriPresDiffeo) (t : ℂ × ℂ) (R : ℝ) :=
  Supported (fun s x ↦ X s x) t R

lemma standing (e : ∀ z, R ≤ ‖z‖ → Φ z = z) (q : ℂ × ℂ) :
    Vary (fun _ ↦ Φ) q R :=
  ⟨fun _ ↦ (Φ.contDiff_one.continuous_fderiv one_ne_zero).continuousAt.comp_of_eq
    continuousAt_snd rfl,fun _ ↦ analyticAt_const,fun _ _ ↦ analyticAt_const,e⟩

lemma wirtinger (h : Vary X p R) (x : ℂ) :
    ContinuousAt (fun y : (ℂ × ℂ) × ℂ ↦ wirtDz (X y.1) y.2) (p,x) ∧
    ContinuousAt (fun y : (ℂ × ℂ) × ℂ ↦ wirtDbar (X y.1) y.2) (p,x) := by
  have a := (h.near x).clm_apply (continuousAt_const (y:=(1:ℂ)))
  have b := (h.near x).clm_apply (continuousAt_const (y:=Complex.I))
  exact ⟨continuousAt_const.mul (a.sub (continuousAt_const.mul b)),
    continuousAt_const.mul (a.add (continuousAt_const.mul b))⟩

lemma relative_cont (h : Vary X p R) (g : Vary Y p R) (x : ℂ) :
    ContinuousAt (fun y : (ℂ × ℂ) × ℂ ↦
      beltramiOfDiffeo ((X y.1).comp (inverse (Y y.1))) (Y y.1 y.2)) (p,x) := by
  simp_rw [(ratio _ _ _).2]
  obtain ⟨a,b⟩ := wirtinger h x
  obtain ⟨c,d⟩ := wirtinger g x
  exact ((c.mul b).sub (d.mul a)).div
    ((c.star.mul a).sub (d.star.mul b)) (ratio (X p) (Y p) x).1

lemma relative_fixed (h : Vary X t R) (g : Vary Y t R) (x : ℂ) (l : R ≤ ‖x‖) :
    ((X t).comp (inverse (Y t))) x = x := by
  change X t ((Y t).toHomeomorph.symm x) = x
  rw [(Y t).symm_eq_self_of_eq_self (g.fixed x l),h.fixed x l]

lemma common (h : ∀ᶠ t in 𝓝 p, Vary X t R ∧ Vary Y t R) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧
      ∀ᶠ t in 𝓝 p, ∀ z, ‖beltramiOfDiffeo ((X t).comp (inverse (Y t))) z‖ ≤ k := by
  obtain ⟨a,i,b,c⟩ := beltramiOfDiffeo_uniform_bound ((X p).comp (inverse (Y p)))
  obtain ⟨k,m,n⟩ := exists_between b
  have j := i.trans m.le
  have u : ∀ᶠ t in 𝓝 p, ∀ x ∈ closedBall (0:ℂ) R,
      ‖beltramiOfDiffeo ((X t).comp (inverse (Y t))) (Y t x)‖ < k := by
    apply DiskIndex.tube (isCompact_closedBall _ _)
    intro x _
    exact (relative_cont h.self_of_nhds.1 h.self_of_nhds.2 x).norm.eventually
      (gt_mem_nhds ((c (Y p x)).trans_lt m))
  refine ⟨k,j,n,?_⟩
  filter_upwards [u,h] with t f g
  intro z
  obtain ⟨x,rfl⟩ := (Y t).toHomeomorph.surjective z
  by_cases v : x ∈ closedBall (0:ℂ) R
  · exact (f x v).le
  have l : R < ‖x‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr v)
  rw [g.2.fixed x l.le,beltramiOfDiffeo_zero_outside _ (relative_fixed g.1 g.2) l,norm_zero]
  exact j


/-- A normalized family over a single open parameter neighborhood.
The straightening and the labeling change have common control at infinity. -/
structure Marking (P : ℂ × ℂ → ℂ → ℂ) (W T S : Set ℂ)
    (Φ : OriPresDiffeo) (J : ℂ × ℂ → OriPresDiffeo)
    (H : ℂ × ℂ → ℂ ≃ₜ ℂ) (R k : ℝ) (t : ℂ × ℂ) : Prop where
  varying : Vary J t R
  outside : ∀ z, R ≤ ‖z‖ → Φ z = z
  bound : ∀ z ∈ W, ‖z‖ < R
  disk : Frame (P t) (W ∩ P t ⁻¹' T) (J t '' S)
    (Φ.comp (inverse (J t))).toHomeomorph
  straight : Model (P t) (W ∩ P t ⁻¹' T) (J t '' S)
    (Φ.comp (inverse (J t))).toHomeomorph (H t) (H t (P t 0))
  coefficient : ∃ B : BeltramiL2, B.μ = pull (P t) (J t '' S) (Φ.comp (inverse (J t))) ∧
    B.k = k ∧ (∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0) ∧
      ∀ z, H t z = z + cauchyTransform (B.solution : ℂ → ℂ) z

theorem markings (d : Region P D W T) (m : p ∈ D)
    (h : (0:ℂ) ∈ Renorm.filled (P p) W) :
    ∃ (S : Set ℂ) (Φ : OriPresDiffeo) (J : ℂ × ℂ → OriPresDiffeo)
        (H : ℂ × ℂ → ℂ ≃ₜ ℂ) (R k : ℝ), 2 < R ∧ 0 ≤ k ∧ k < 1 ∧
        ∀ᶠ t in 𝓝 p, t ∈ D ∧ Marking P W T S Φ J H R k t := by
  obtain ⟨S,Φ,Δ,J,_,_,u⟩ := moving_frames d m h
  obtain ⟨a,_,v⟩ := Φ.support_bound
  obtain ⟨b,l⟩ := d.compact.isBounded.exists_norm_le
  let R := max (max a b) 2 + 1
  have r : 2 < R := by unfold R;linarith [le_max_right (max a b) 2]
  have e (x : ℂ) (i : R ≤ ‖x‖) : Φ x = x := by
    apply v;unfold R at i;linarith [le_max_left a b,le_max_left (max a b) 2]
  have g (x : ℂ) (i : x ∈ W) : ‖x‖ < R := by
    unfold R;linarith [l x (subset_closure i),le_max_right a b,le_max_left (max a b) 2]
  have z : ∀ᶠ t in 𝓝 p, Vary (fun _ ↦ Φ) t R ∧ Vary J t R := by
    filter_upwards [eventually_eventually_nhds.mpr u] with t i
    exact ⟨standing e t,supported (P:=P) (p:=p) (Δ:=Δ) (S:=S) (T:=T)
      (i.mono (fun _ j ↦ ⟨j.2.1,j.2.2.1⟩)) g⟩
  obtain ⟨k,a₀,b₀,y⟩ := common z
  have w : ∀ᶠ t in 𝓝 p, ∃ L : ℂ ≃ₜ ℂ, t ∈ D ∧
      Marking P W T S Φ J (fun _ ↦ L) R k t := by
    filter_upwards [u,z,y] with t i j n
    obtain ⟨L,B,f,g₀,h₀,c,o⟩ := solve_frame (d.fiber t i.1) i.2.2.2 r
      (relative_fixed j.1 j.2) a₀ b₀ n
    exact ⟨L,i.1,j.2,e,g,i.2.2.2,o,B,f,g₀,h₀,c⟩
  obtain ⟨E,o,n,i⟩ := _root_.eventually_nhds_iff.mp w
  choose! H s using o
  refine ⟨S,Φ,J,H,R,k,r,a₀,b₀,?_⟩
  filter_upwards [n.eventually_mem i] with t j
  obtain ⟨v,b,c,a,f,q,l⟩ := s t j
  exact ⟨v,b,c,a,f,q,l⟩


lemma relative_holo (h : Vary X t R) (A : OriPresDiffeo) (x : ℂ) :
    AnalyticAt ℂ (fun s ↦ beltramiOfDiffeo ((X s).comp A) x) t := by
  have d (v : ℂ) : AnalyticAt ℂ (fun s ↦ fderiv ℝ (((X s).comp A) : ℂ → ℂ) x v) t := by
    apply (h.tangent (A x) (fderiv ℝ (A : ℂ → ℂ) x v)).congr
    filter_upwards with s
    change _ = fderiv ℝ ((X s : ℂ → ℂ) ∘ (A : ℂ → ℂ)) x v
    rw [fderiv_comp x ((X s).contDiff_one.differentiable one_ne_zero _)
      (A.contDiff_one.differentiable one_ne_zero _)]
    rfl
  exact (analyticAt_const.fun_mul ((d 1).fun_add (analyticAt_const.fun_mul (d Complex.I)))).div
    (analyticAt_const.fun_mul ((d 1).fun_sub (analyticAt_const.fun_mul (d Complex.I))))
    (wirtDz_ne_zero_of_diffeo ((X t).comp A) x)

lemma pull_holo (h : Vary X t R) (A : OriPresDiffeo) (f : ℂ → ℂ) (S : Set ℂ) (x : ℂ) :
    AnalyticAt ℂ (fun s ↦ pull f S ((X s).comp A) x) t := by
  by_cases a : ∃ n, x ∈ escapeLevel f S univ n
  · obtain ⟨n,i⟩ := a
    simp only [pull,dhPullback_eq_on_level i]
    exact (relative_holo h A _).fun_mul analyticAt_const
  have e (s) : pull f S ((X s).comp A) x = 0 := by
    unfold pull dhPullback
    refine Eq.trans (tsum_congr ?_) (show (∑' _ : ℕ, (0:ℂ)) = 0 from tsum_zero)
    exact fun n ↦ indicator_of_notMem (fun i ↦ a ⟨n,i⟩) _
  simp only [e]
  exact analyticAt_const

lemma dependence (o : IsOpen D) (r : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (C : ℂ × ℂ → BeltramiL2)
    (a : ∀ t ∈ D, (C t).k ≤ k)
    (b : ∀ t ∈ D, ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → (C t).μ z = 0)
    (c : ∀ᵐ z ∂volume, AnalyticOnNhd ℂ (fun t ↦ (C t).μ z) D) (x : ℂ) :
    AnalyticOnNhd ℂ (fun t ↦ x + cauchyTransform ((C t).solution : ℂ → ℂ) x) D := by
  apply axes o
  intro g m
  have e : IsOpen (g ⁻¹' D) := o.preimage (continuousOn_univ.mp m.continuousOn)
  apply ahlfors_bers_holomorphic_dependence e r i j (fun t ↦ C (g t))
    (fun _ l ↦ a _ l) (fun _ l ↦ b _ l) _ x
  filter_upwards [c] with z u
  exact fun t l ↦ ((u _ l).comp (m t (mem_univ _))).differentiableAt.differentiableWithinAt


/-- The relative coefficient uses the exit levels of a fixed map.
The change between frames need not itself round the gluing disk. -/
lemma against (d : Renorm.QuadraticLike f U V) (o : IsOpen S) (l : S ⊆ U)
    (b : ∀ z ∈ S, ‖z‖ < R) (m : ∀ z, R ≤ ‖z‖ → Φ z = z)
    (i : 0 ≤ k) (j : k < 1) (v : ∀ z, ‖beltramiOfDiffeo Φ z‖ ≤ k) :
    ∃ B : BeltramiL2, B.μ = pull f S Φ ∧ B.k = k ∧
      ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0 := by
  have s (z) (a : z ∉ closedBall (0:ℂ) R) : pull f S Φ z = 0 := by
    have h : R < ‖z‖ := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr a)
    rw [pull_outside (fun e ↦ (b _ e).not_ge h.le)]
    exact beltramiOfDiffeo_zero_outside Φ m h
  have u : Measurable (pull f S Φ) :=
    dhPullback_measurable o isOpen_univ (d.analytic.differentiableOn.mono l)
      (beltramiOfDiffeo_continuous Φ).measurable
  obtain ⟨B,e,g,_⟩ := beltrami_of_finite_area_support u.aestronglyMeasurable
    measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top.ne i j
    (Eventually.of_forall (dhPullback_norm_le i (fun z _ ↦ v z))) (Eventually.of_forall s)
  exact ⟨B,e,g,e.symm ▸ s⟩

lemma cancel_pull (f : ℂ → ℂ) (S : Set ℂ) (A : OriPresDiffeo) (z : ℂ) :
    pull f S (A.comp (inverse A)) z = 0 := by
  have e : (A.comp (inverse A) : ℂ → ℂ) = id := by
    funext x
    exact A.toHomeomorph.apply_symm_apply x
  have u (x : ℂ) : beltramiOfDiffeo (A.comp (inverse A)) x = 0 := by
    rw [beltramiOfDiffeo,e,wirtDbar_of_differentiableAt_complex differentiableAt_id,zero_div]
  simp [pull,dhPullback,u]

structure Source (f : ℂ → ℂ) (U S : Set ℂ) (Φ : OriPresDiffeo) (H : ℂ ≃ₜ ℂ)
    (R : ℝ) : Prop where
  principal : MomentDbar.PrincipalOn H (Renorm.filled f U)
  normalized : Tendsto (fun z ↦ H z - z) (cocompact ℂ) (𝓝 0)
  solution : ∃ B : BeltramiL2, B.μ = pull f S Φ ∧
    (∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0) ∧
      ∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z

theorem fixed_plane (d : Renorm.QuadraticLike f U V) (o : IsOpen S)
    (l : S ⊆ U) (w : Renorm.filled f U ⊆ S)
    (r : 0 < R) (b : ∀ z ∈ S, ‖z‖ < R)
    (h : ∀ᶠ t in 𝓝 q, Vary J t R) :
    ∃ (L : ℂ × ℂ → ℂ ≃ₜ ℂ) (E : Set (ℂ × ℂ)), IsOpen E ∧ q ∈ E ∧
      (∀ z, L q z = z) ∧ (∀ z, AnalyticOnNhd ℂ (fun t ↦ L t z) E) ∧
      ∀ t ∈ E, Source f U S ((J t).comp (inverse (J q))) (L t) R := by
  have a := standing h.self_of_nhds.fixed
  obtain ⟨k,i,j,v⟩ := common (Y:=fun _ ↦ J q) (h.and (Eventually.of_forall a))
  obtain ⟨E,s,g,m⟩ := _root_.eventually_nhds_iff.mp (h.and v)
  have u (t) (e : t ∈ E) := against d o l b (relative_fixed (s _ e).1 (a t)) i j (s _ e).2
  have : Nonempty BeltramiL2 := ⟨(u _ m).choose⟩
  choose! C c using u
  have p (t) (e : t ∈ E) := beltrami_mrmt_bimeasurableNullHomeo (C t) r
    (Eventually.of_forall (c t e).2.2)
  choose! L y using p
  have n (t) (e : t ∈ E) (z) :
      L t z = z + cauchyTransform ((C t).solution : ℂ → ℂ) z := by
    obtain ⟨_,_,_,_,f,_⟩ := y t e
    exact f z
  refine ⟨L,E,g,m,?_,?_,?_⟩
  · intro z
    rw [n q m,clear_zero _ (fun x ↦ by rw [(c q m).1,cancel_pull]),add_zero]
  · intro z t e
    have a₀ : ∀ᵐ x ∂volume, AnalyticOnNhd ℂ (fun t ↦ (C t).μ x) E := by
      apply Eventually.of_forall
      intro x t e
      apply (pull_holo (s t e).1 (inverse (J q)) f S x).congr
      filter_upwards [g.eventually_mem e] with t k
      rw [(c t k).1]
    apply (dependence g r i j C (fun t k ↦ (c t k).2.1.le)
      (fun t k ↦ Eventually.of_forall (c t k).2.2) a₀ z t e).congr
    exact (g.eventually_mem e).mono fun t k ↦ (n t k z).symm
  intro t e
  obtain ⟨_,_,_,_,_,_,_,f₀,_⟩ := y t e
  refine ⟨principal_solution (C t) (b:=0) r (c t e).2.2 ?_
    (fun x ↦ by rw [add_zero,n t e]),f₀,C t,(c t e).1,(c t e).2.2,n t e⟩
  intro x u
  rw [(c t e).1]
  apply dhPullback_zero_on_filled
  exact fun n ↦ w (Renorm.Envelope.repeat_filled u n)

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.markings
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.fixed_plane
