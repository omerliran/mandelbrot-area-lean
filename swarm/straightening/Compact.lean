import Rigid
import MandelbrotArea.NormalFamilyBoundary
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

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

open Temperate
variable {r K : ℝ} {ω : ℝ → ℝ} {ι₀ : Type} {p₀ : ℝ}

/-- A common Lᵖ bound depending on the support and the common
coefficient bound, for any allowed exponent. -/
lemma common_lp (K R : ℝ) (i : 2 < p₀) (j : p₀ ≤ 4)
    (l : K * beurlingLpBound p₀ < 1) :
    ∃ C : ℝ, ∀ B : BeltramiL2, B.k ≤ K →
      (∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0) →
      MemLp (B.solution : ℂ → ℂ) (ENNReal.ofReal p₀) volume ∧
      (∫ z : ℂ, ‖(B.solution : ℂ → ℂ) z‖ ^ p₀) ^ (1 / p₀) ≤ C := by
  let D := closedBall (0:ℂ) R
  let F := D.indicator (fun _ : ℂ ↦ K)
  let q := ENNReal.ofReal p₀
  have u : 0 < p₀ := by linarith
  have o : MemLp F q volume := memLp_indicator_const q measurableSet_closedBall.nullMeasurableSet K
    (Or.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  refine ⟨(1 - K * beurlingLpBound p₀)⁻¹ * (eLpNorm F q volume).toReal,fun B m s ↦ ?_⟩
  have v := mul_le_mul_of_nonneg_right m (beurlingLpBound_pos p₀).le
  have b := v.trans_lt l
  obtain ⟨h,e⟩ := beltrami_solution_memLp_of_finite_area_support B measurableSet_closedBall
    (isCompact_closedBall _ _).measure_lt_top.ne (Eventually.of_forall s) i.le j b
  refine ⟨h,?_⟩
  have r := lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr u).ne'
    ENNReal.ofReal_ne_top h.aestronglyMeasurable
  rw [← toReal_eLpNorm,ENNReal.toReal_ofReal u.le,← one_div] at r
  rw [← r]
  refine e.trans (mul_le_mul (inv_anti₀ (sub_pos.mpr l) (sub_le_sub_left v _))
    ?_ ENNReal.toReal_nonneg (inv_nonneg.mpr (sub_pos.mpr l).le))
  apply ENNReal.toReal_mono o.eLpNorm_ne_top
  apply eLpNorm_mono_ae B.measurable
  filter_upwards [B.ae_bound] with z y
  by_cases h₀ : z ∈ D
  · rw [show F z = K from indicator_of_mem h₀ _,Real.norm_eq_abs]
    exact (y.trans m).trans (le_abs_self _)
  rw [s z h₀,norm_zero]
  exact norm_nonneg _

/-- The solutions for all coefficients with this support and distortion
have a common displacement bound and modulus of continuity. -/
theorem uniform_control (r : 0 < R) (a : 0 ≤ K) (b : K < 1) :
    ∃ C : ℝ, ∃ ω : ℝ → ℝ, ∀ B : BeltramiL2, B.k ≤ K →
      (∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0) →
      ∀ H : ℂ ≃ₜ ℂ, (∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) →
        Control H C ω := by
  obtain ⟨p,i,j,l⟩ := exists_p_mul_beurlingLpBound_lt_one a b
  obtain ⟨M,e⟩ := common_lp K R i j l
  have p₁ : 0 < p := by linarith
  let q := p / (p - 1)
  let D := Real.pi⁻¹ * ((2 * Real.pi / (2 - q)) * (3 * R) ^ (2 - q)) ^ (1 / q)
  let A := Real.pi⁻¹ * (doubleCauchyConst q) ^ (1/q)
  let α := 1 - 2 / p
  have u : 0 < α := sub_pos.mpr ((div_lt_one p₁).mpr (by linarith))
  have n : 0 ≤ A := mul_nonneg (by positivity) (Real.rpow_nonneg (doubleCauchyConst_nonneg q) _)
  refine ⟨|D| * M,fun t ↦ t + A * M * t ^ α,fun B k s H h ↦ ?_⟩
  obtain ⟨d,v⟩ := e B k s
  have y : ∀ᵐ z ∂volume, z ∉ closedBall (0:ℂ) R → B.solution z = 0 := by
    filter_upwards [B.solution_ae_eq] with z t g
    rw [t,s _ g,zero_mul]
  refine ⟨?_,fun z ↦ ?_,fun z w ↦ ?_⟩
  · have o : ContinuousAt (fun t : ℝ ↦ t + A * M * t ^ α) 0 :=
      continuousAt_id.add (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr u.le)))
    simpa only [ContinuousAt,Real.zero_rpow u.ne',mul_zero,add_zero] using o
  · rw [h,add_sub_cancel_left]
    refine (cauchyTransform_integrable_and_norm_le i r d y z).2.trans
      (mul_le_mul (le_abs_self D) v ?_ (abs_nonneg D))
    exact Real.rpow_nonneg (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [dist_eq_norm,h,h,add_sub_add_comm,dist_eq_norm]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  exact (cauchyTransform_holder i r d y z w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v n)
      (Real.rpow_nonneg (norm_nonneg _) _))

/-- Lift each given principal solution to a disk of the prescribed
radius. A common coefficient bound makes this radius uniform. -/
lemma extend_disk (B : BeltramiL2) (p : 0 < R) (u : 1 < r) (v : r * B.k < 1)
    (s : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (h : ∀ z, H z = z + cauchyTransform (B.solution : ℂ → ℂ) z) :
    ∃ L : ℂ → ℂ ≃ₜ ℂ, Disk L r ∧ L 1 = H ∧
      ∀ t ∈ ball (0:ℂ) r, ∀ z, L t z =
        z + cauchyTransform ((scale B t).solution : ℂ → ℂ) z := by
  have m (t) (i : t ∈ ball (0:ℂ) r) :
      ∀ᵐ z : ℂ ∂volume, z ∉ closedBall (0:ℂ) R → (scale B t).μ z = 0 :=
    Eventually.of_forall fun z l ↦ by rw [(scaled B v i).2,s _ l,mul_zero]
  have j (t) (i : t ∈ ball (0:ℂ) r) : ∃ G : ℂ ≃ₜ ℂ, ∀ z, G z =
      z + cauchyTransform ((scale B t).solution : ℂ → ℂ) z := by
    obtain ⟨G,_,_,_,_,e,_⟩ := beltrami_mrmt_bimeasurableNullHomeo (scale B t) p (m t i)
    exact ⟨G,e⟩
  choose! L d using j
  have g := zero_lt_one.trans u
  refine ⟨L,⟨?_,?_⟩,?_,d⟩
  · intro z
    have o : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self g
    rw [d _ o,clear_zero _ (fun x ↦ by rw [(scaled B v o).2,zero_mul]),add_zero]
  · have a := ahlfors_bers_holomorphic_dependence isOpen_ball p
      (mul_nonneg g.le B.k_nonneg) v (scale B) (fun _ i ↦ (scaled B v i).1) m
      (Eventually.of_forall fun z ↦ (differentiable_id.mul_const (B.μ z)).differentiableOn.congr
        (fun t i ↦ (scaled B v i).2 z))
    intro z
    exact ((a z).congr (fun t i ↦ d t i z)).analyticOnNhd isOpen_ball
  ext z
  rw [d 1 (mem_ball_zero_iff.mpr (by rwa [norm_one])),scale_one,h]

variable {H₀ : ℂ × ℂ → ℂ ≃ₜ ℂ} {η : ι₀ → ℂ × ℂ}

lemma compact_disks (p : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (d : ∀ x, Marking P W T S Φ J H₀ R k (η x)) :
    ∃ (r C : ℝ) (ω : ℝ → ℝ) (L : ι₀ → ℂ → ℂ ≃ₜ ℂ), Family L r C ω ∧
      ∀ x, L x 1 = H₀ (η x) := by
  obtain ⟨ρ,u,v⟩ : ∃ r : ℝ, 1 < r ∧ r * k < 1 := by
    have t : ContinuousAt (fun x : ℝ ↦ x * k) 1 := by fun_prop
    exact (eventually_mem_nhdsWithin.and ((t.eventually (gt_mem_nhds
      (show 1 * k < 1 by rw [one_mul];exact j))).filter_mono
        (nhdsWithin_le_nhds (s:=Ioi (1:ℝ))))).exists
  obtain ⟨C,ω,m⟩ := uniform_control p (mul_nonneg (zero_lt_one.trans u).le i) v
  choose B g using fun x ↦ (d x).coefficient
  have b (x) : ρ * (B x).k < 1 := by rwa [(g x).2.1]
  choose L t using fun x ↦ extend_disk (B x) p u (b x) (g x).2.2.1 (g x).2.2.2
  refine ⟨ρ,C,ω,L,⟨u,fun x ↦ (t x).1,?_⟩,fun x ↦ (t x).2.1⟩
  intro x z l
  apply m (scale (B x) z) (by rw [← (g x).2.1];exact (scaled _ (b x) l).1)
    _ _ ((t x).2.2 z l)
  intro y q
  rw [(scaled _ (b x) l).2,(g x).2.2.1 _ q,mul_zero]

lemma Marking.oriented (p : 0 < R) (d : Marking P W T S Φ J H₀ R k q) :
    Oriented (H₀ q) ∧ ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ (H₀ q) z := by
  obtain ⟨B,_,_,s,e⟩ := d.coefficient
  obtain ⟨r,L,l,_,v,i,j⟩ := scaled_homeos B p s
  have a : (1:ℂ) ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (by rwa [norm_one])
  have b : Disk L r := ⟨i,j⟩
  have y : L 1 = H₀ q := by ext z;rw [v 1 a,scale_one,e]
  exact ⟨y ▸ b.oriented a,(normalized_data _ p s e).2.2.2⟩

/-- The two labels are joined by a disk of constant potential. -/
theorem cluster_path (d : Region P D W T) (m : q ∈ D) (p : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (h : Marking P W T S Φ J H₀ R k q)
    (b : ∀ x, Marking P W T S Φ J H₀ R k (η x))
    {l : Ultrafilter ι₀} (t : Tendsto η (l : Filter ι₀) (𝓝 q)) :
    ∃ v : ℂ, Tendsto (fun x ↦ H₀ (η x) (P (η x) 0)) (l : Filter ι₀) (𝓝 v) ∧
      Sink.Path (H₀ q (P q 0)) v := by
  obtain ⟨r,C,ω,A,g,e⟩ := compact_disks p i j b
  obtain ⟨L,u,a⟩ := g.limit l
  obtain ⟨o,y⟩ := a 1 g.ends
  have w (x) : Control (H₀ (η x)) C ω := by rw [← e];exact g.control x _ g.ends
  have n (z) : Tendsto (fun x ↦ H₀ (η x) z) (l : Filter ι₀) (𝓝 (L 1 z)) := by
    simpa only [e] using y z
  have s : J q '' S ⊆ W := fun _ j ↦ (h.disk.compact (subset_closure j)).1
  obtain ⟨k₀,x⟩ := Temperate.pass (Y:=fun p ↦ (J p).toHomeomorph) (Φ:=Φ.toHomeomorph)
    (H₀:=H₀) (H₁:=L 1) d m s (s h.disk.critical) t
    (fun z ↦ (h.varying.point z).continuousAt) w n (fun i ↦ (b i).straight.relation)
  refine ⟨_,k₀,?_⟩
  have v : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ (L 1) z :=
    Temperate.exterior (F:=fun x ↦ H₀ (η x)) w (fun i ↦ ((b i).oriented p).2) n
  obtain ⟨h₀,h₁⟩ := h.oriented p
  obtain ⟨R₀,r₀,v₀⟩ := relative_outside h₁ v
  have b₀ := u.oriented g.ends
  have c₀ := relative_change h₀ b₀ h.straight.chart.principal.displacement ⟨_,o.displacement⟩
  have y₀ := Temperate.normalize (a:=L 1 (P q 0)) o.displacement
    ((Normalize.exterior h.disk h.far).mono fun z m ↦ by rw [← m];exact x z)
  exact path_change c₀ (Variation.relative h₀ b₀)
    (relative_limit h.straight.normalized y₀) r₀ v₀
    (Temperate.conjugate h.straight.relation x)

/-- Every ultralimit straightens the same glued plane. The invariance
argument identifies its parameter as soon as either parameter lies
outside the interior of M. -/
theorem cluster_value (d : Region P D W T) (m : q ∈ D) (p : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (h : Marking P W T S Φ J H₀ R k q)
    (b : ∀ x, Marking P W T S Φ J H₀ R k (η x))
    {l : Ultrafilter ι₀} (t : Tendsto η (l : Filter ι₀) (𝓝 q)) :
    ∃ v : ℂ, Tendsto (fun x ↦ H₀ (η x) (P (η x) 0)) (l : Filter ι₀) (𝓝 v) ∧
      (H₀ q (P q 0) ∉ interior M ∨ v ∉ interior M → H₀ q (P q 0) = v) := by
  obtain ⟨v,t,y⟩ := cluster_path d m p i j h b t
  exact ⟨v,t,y.identify⟩

/-- Retain the deformation disk for every cluster label. -/
theorem marking_path (d : Region P D W T) (p : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (h : ∀ᶠ t in 𝓝 q, t ∈ D ∧ Marking P W T S Φ J H₀ R k t) :
    ∀ l : Ultrafilter (ℂ × ℂ), (l : Filter (ℂ × ℂ)) ≤ 𝓝 q → ∃ v : ℂ,
      Tendsto (uncurry (label P H₀)) (l : Filter (ℂ × ℂ)) (𝓝 v) ∧
        Sink.Path (uncurry (label P H₀) q) v := by
  intro l y
  let η := fun t ↦ if Marking P W T S Φ J H₀ R k t then t else q
  have b (x) : Marking P W T S Φ J H₀ R k (η x) := by
    unfold η
    split
    · assumption
    exact h.self_of_nhds.2
  have e : id =ᶠ[↑l] η := (h.filter_mono y).mono
    fun t v ↦ (ite_eq_left v.2).symm
  have t : Tendsto η (↑l) (𝓝 q) := (tendsto_id.mono_left y).congr' e
  obtain ⟨v,m,n⟩ := cluster_path d h.self_of_nhds.1 p i j h.self_of_nhds.2 b t
  refine ⟨v,m.congr' ?_,n⟩
  filter_upwards [e] with z u
  rw [← u]
  rfl


/-- The local marked label has a unique cluster value whenever its
value, or any of its cluster values, lies outside the interior of M. -/
theorem marking_cluster (d : Region P D W T) (p : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (h : ∀ᶠ t in 𝓝 q, t ∈ D ∧ Marking P W T S Φ J H₀ R k t) :
    Temperate.Cluster (uncurry (label P H₀)) q := by
  intro l y
  obtain ⟨v,t,u⟩ := marking_path d p i j h l y
  exact ⟨v,t,u.identify⟩

theorem continuous_off (d : Region P D W T) (p : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (h : ∀ᶠ t in 𝓝 q, t ∈ D ∧ Marking P W T S Φ J H₀ R k t)
    (u : q ∉ interior (uncurry (label P H₀) ⁻¹' M)) :
    ContinuousAt (uncurry (label P H₀)) q :=
  (marking_cluster d p i j h).off u

/-- The same family has principal charts, analytic equations on
connected fibers and continuity off the interior connected locus. -/
theorem boundary_regular (d : Region P D W T) (m : p ∈ D)
    (h : (0:ℂ) ∈ Renorm.filled (P p) W) :
    ∃ (S : Set ℂ) (Φ : OriPresDiffeo) (J : ℂ × ℂ → OriPresDiffeo)
        (H : ℂ × ℂ → ℂ ≃ₜ ℂ) (R k : ℝ), 2 < R ∧ 0 ≤ k ∧ k < 1 ∧
        ∀ᶠ t in 𝓝 p, t ∈ D ∧ Marking P W T S Φ J H R k t ∧
          (label P H t.1 t.2 ∈ M →
            CutAt (Fiber (label P H) (label P H t.1 t.2)) t.1 t.2) ∧
          (t ∉ interior (uncurry (label P H) ⁻¹' M) →
            ContinuousAt (uncurry (label P H)) t) := by
  obtain ⟨S,Φ,J,H,R,k,b,i,j,u⟩ := markings d m h
  refine ⟨S,Φ,J,H,R,k,b,i,j,?_⟩
  filter_upwards [u,u.eventually_nhds] with t a v
  exact ⟨a.1,a.2,marking_equations d (by linarith) v,continuous_off d (by linarith) i j v⟩

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.uniform_control
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.cluster_value
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.marking_cluster
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.continuous_off
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.boundary_regular

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.cluster_path
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.marking_path
