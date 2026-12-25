import Attracting
import MandelbrotArea.HybridDiskBlend


open Set Filter MeasureTheory Metric Function

namespace MandelbrotArea.Periods.Renorm

/-- Full hybrid straightening data for a quadratic-like map `(f, U, V)` to `quad c'`,
matching Douady–Hubbard Straightening Theorem 1. -/
structure HybridStraightening (f : ℂ → ℂ) (U V : Set ℂ) (c' : ℂ) : Prop where
  ql : QuadraticLike f U V
  exists_conj : ∃ (φ : ℂ ≃ₜ ℂ) (U' : Set ℂ),
    IsOpen U' ∧ filled f U ⊆ U' ∧ U' ⊆ U ∧
    φ 0 = 0 ∧
    DifferentiableOn ℂ (φ : ℂ → ℂ) (interior (filled f U)) ∧
    (∀ z ∈ U', φ (f z) = quad c' (φ z)) ∧
    (φ : ℂ → ℂ) '' filled f U = {w : ℂ | ∃ R : ℝ, ∀ k : ℕ, ‖(quad c')^[k] w‖ ≤ R}

/-- Parameter `c` admits a period-`n+1` quadratic-like return whose filled Julia set is
isolated inside the fixed open set `Ω`. -/
def HasIsolatedReturn (n : ℕ) (Ω : Set ℂ) (c : ℂ) : Prop :=
  ∃ U V : Set ℂ, QuadraticLike ((quad c)^[n + 1]) U V ∧
    0 ∈ filled ((quad c)^[n + 1]) U ∧
    filled ((quad c)^[n + 1]) U ⊆ Ω ∧
    closure Ω ⊆ U

end MandelbrotArea.Periods.Renorm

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
variable {H₀ : ℂ × ℂ → ℂ ≃ₜ ℂ} {η : ι₀ → ℂ × ℂ}

open HybridDisk
variable {Y₁ : ℂ → ℂ ≃ₜ ℂ} {γ : ℂ → ℂ × ℂ}

lemma post_slope (d : DifferentiableAt ℝ f x) (l : DifferentiableAt ℂ g (f x))
    (h : Slope f μ x) : Slope (g ∘ f) μ x := by
  obtain ⟨a,b⟩ := wirt_chain_rule d (l.restrictScalars ℝ)
  unfold Slope at h ⊢
  rw [a,b,wirtDbar_eq_zero_of_differentiableAt l,zero_mul,zero_mul,add_zero,add_zero,h,
    mul_left_comm]

/-- The coefficient is read on the fixed dynamical plane, without
differentiating any chart in the parameter direction. -/
lemma blend_slope (d : Frame f U S Φ.toHomeomorph) (e : Frame g V T Ψ.toHomeomorph)
    (m : Model f U S Φ.toHomeomorph H₁ a) (l : Model g V T Ψ.toHomeomorph H₂ b)
    (k : Fits f g S Φ.toHomeomorph Ψ.toHomeomorph (Y₁ w))
    (h : Variation.Disk Y₁ r) (i : w ∈ ball (0:ℂ) r)
    (j : ∀ᵐ z ∂volume, Slope H₁ μ z)
    (c : ∀ z ∉ Renorm.filled f U,
      DifferentiableAt ℂ (H₁.symm.trans ((Y₁ w).trans H₂)) (H₁ z)) :
    ∀ᵐ z ∂volume, Slope ((Y₁ w).trans H₂) (blend (Renorm.filled f U) μ (Y₁ w)) z := by
  have y := h.join i
  filter_upwards [m.chart.principal.1.differentiable,j,y.differentiable,
    y.ae_pull l.chart.principal.conformal,h.parts i] with z d₀ j₀ d₁ l₀ t
  by_cases v : z ∈ Renorm.filled f U
  · apply post_slope (f:=Y₁ w) (g:=H₂) d₁ (l₀ (k.maps d e v))
    rw [Slope,blend,piecewise,ite_eq_left v,other_part,main_part,t.1]
  have u : Slope H₁ (blend (Renorm.filled f U) μ (Y₁ w)) z := by
    rwa [Slope,blend,piecewise,ite_eq_right v]
  have x := post_slope d₀ (c z v) u
  have a₀ : ((H₁.symm.trans ((Y₁ w).trans H₂)) : ℂ → ℂ) ∘ (H₁ : ℂ → ℂ) =
      (Y₁ w).trans H₂ := by funext u;simp
  rwa [a₀] at x

/-- Identify the normalized solution of the fixed-plane equation
with the actual moving chart composed with its return motion. -/
lemma solve_blend (d : Frame f U S Φ.toHomeomorph) (e : Frame g V T Ψ.toHomeomorph)
    (m : Model f U S Φ.toHomeomorph H₁ a) (l : Model g V T Ψ.toHomeomorph H₂ b)
    (k : Fits f g S Φ.toHomeomorph Ψ.toHomeomorph (Y₁ w))
    (h : Variation.Disk Y₁ r) (i : w ∈ ball (0:ℂ) r)
    (v : (0:ℂ) ∈ Renorm.filled f U)
    (j : ∀ᵐ z ∂volume, Slope H₁ μ z)
    (n : ∀ z, R ≤ ‖z‖ → Y₁ w z = z)
    (p : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H₁ z)
    (q : ∀ z ∉ closedBall (0:ℂ) R, DifferentiableAt ℂ H₂ z)
    (b₀ : 0 < R) (u : B.μ = blend (Renorm.filled f U) μ (Y₁ w))
    (s : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0) :
    f 0 + cauchyTransform (B.solution : ℂ → ℂ) (f 0) = b := by
  obtain ⟨x,t,c⟩ := matching d e m l k v n p q
  have y := blend_slope d e m l k h i j c
  have z : ∃ C : ℝ, ∀ a, ‖Y₁ w a - a‖ ≤ C := by
    obtain ⟨C,g⟩ := ((isCompact_closedBall (0:ℂ) R).image
      ((Y₁ w).continuous.sub continuous_id)).isBounded.exists_norm_le
    refine ⟨max C 0,fun a ↦ ?_⟩
    by_cases b : R ≤ ‖a‖
    · rw [n _ b,sub_self,norm_zero]; exact le_max_right _ _
    exact (g _ (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr
      (le_of_not_ge b)))).trans (le_max_left _ _)
  have d₀ : Change (Y₁ w) ∅ :=
    direct (h.join i) z (Eventually.of_forall fun _ j ↦ j.elim)
  have d₁ := l.chart.principal
  have d₂ : Change ((Y₁ w).trans H₂) ∅ :=
    d₀.trans (direct d₁.1 d₁.displacement d₁.conformal) (fun _ j ↦ j.elim)
  obtain ⟨H,_,_,_,_,a₀,_⟩ :=
    beltrami_mrmt_bimeasurableNullHomeo B b₀ (Eventually.of_forall s)
  obtain ⟨a₁,a₂,a₃,_⟩ := normalized_data B b₀ s a₀
  rw [← u] at y
  have e₀ := normalized_unique a₁ d₂ a₂ t a₃ y
  rw [← a₀,e₀,x]

/-- Principal solutions of the blended coefficients depend
holomorphically on the parameter on a half-radius disk. -/
lemma blend_dependence (h : Variation.Disk Y₁ r) (l : 0 < r)
    (m : MeasurableSet S) (v : S ⊆ closedBall (0:ℂ) R) (p : 0 < R)
    (s : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (x : ℂ) (b : ℂ → ℂ)
    (e : ∀ t ∈ ball (0:ℂ) r, ∀ C : BeltramiL2,
      C.μ = blend S B.μ (Y₁ t) →
      (∀ z ∉ closedBall (0:ℂ) R, C.μ z = 0) →
      x + cauchyTransform (C.solution : ℂ → ℂ) x = b t) : AnalyticAt ℂ b 0 := by
  have i : 0 ≤ max B.k (1/2) := B.k_nonneg.trans (le_max_left _ _)
  have j : max B.k (1/2) < 1 := max_lt B.k_lt_one (by norm_num)
  have u (t) (a : t ∈ ball (0:ℂ) (r/2)) :
      ∃ C : BeltramiL2, C.μ = blend S B.μ (Y₁ t) ∧ C.k = max B.k (1/2) ∧
        ∀ z ∉ closedBall (0:ℂ) R, C.μ z = 0 := by
    obtain ⟨o,d,w⟩ := HybridDisk.data h m v B.measurable B.ae_bound s a
    obtain ⟨C,c,g,_⟩ := beltrami_of_finite_area_support o measurableSet_closedBall
      (isCompact_closedBall _ _).measure_lt_top.ne i j d (Eventually.of_forall w)
    exact ⟨C,c,g,c.symm ▸ w⟩
  have : Nonempty BeltramiL2 := ⟨B⟩
  choose! C a using u
  have q := ball_subset_ball (x:=(0:ℂ)) (half_le_self l.le)
  have d : ∀ᵐ z ∂volume, DifferentiableOn ℂ (fun t ↦ (C t).μ z) (ball 0 (r/2)) := by
    filter_upwards [varies h S B.μ] with z g
    apply DifferentiableOn.congr (g.differentiableOn.mono q)
    exact fun t c ↦ congrFun (a _ c).1 z
  have y := ahlfors_bers_holomorphic_dependence isOpen_ball p i j C
    (fun t v ↦ (a t v).2.1.le) (fun t v ↦ Eventually.of_forall (a t v).2.2) d x
  have n := mem_ball_self (x:=(0:ℂ)) (half_pos l)
  exact (y.analyticOnNhd isOpen_ball 0 n).congr
    ((isOpen_ball.eventually_mem n).mono fun t c ↦ e t (q c) _ (a t c).1 (a t c).2.2)

/-- On every connected disk the marked exterior coordinates give
exactly the parameter family used in the first-exit construction. -/
lemma marked_family (d : Region P D W T) (l : 0 < r)
    (o : AnalyticOnNhd ℂ γ (ball 0 r))
    (m : ∀ t ∈ ball (0:ℂ) r, γ t ∈ D)
    (u : ∀ t ∈ ball (0:ℂ) r, Marking P W T S Φ J H₀ R k (γ t))
    (v : ∀ t ∈ ball (0:ℂ) r, label P H₀ (γ t).1 (γ t).2 ∈ M) :
    LiftDisk.Family (fun t ↦ P (γ t)) (fun t ↦ W ∩ P (γ t) ⁻¹' T) (fun _ ↦ T)
      (fun t ↦ J (γ t) '' S) (fun t ↦ (Φ.comp (inverse (J (γ t)))).toHomeomorph) r R := by
  refine ⟨HybridDisk.restrict d l o m,?_,?_,?_,?_⟩
  · intro t i
    have h := u t i
    exact ⟨d.fiber _ (m _ i),h.disk,h.straight.chart.critical.mp (v t i),
      _,_,h.straight⟩
  · intro z t i
    exact ((u t i).varying.point (Φ.toHomeomorph.symm z)).comp (o t i)
  · intro t i z j
    exact relative_fixed (standing (u t i).outside _) (u t i).varying z j
  intro t i z a
  exact (u t i).bound z ((u t i).disk.compact (subset_closure a)).1

/-- A holomorphic line of connected maps through a base point
with empty filled interior has a holomorphic straightening label. -/
theorem empty_line (d : Region P D W T) (p : 0 < R) (l : 0 < r)
    (o : AnalyticOnNhd ℂ γ (ball 0 r))
    (m : ∀ t ∈ ball (0:ℂ) r, γ t ∈ D)
    (u : ∀ t ∈ ball (0:ℂ) r, Marking P W T S Φ J H₀ R k (γ t))
    (v : ∀ t ∈ ball (0:ℂ) r, label P H₀ (γ t).1 (γ t).2 ∈ M)
    (e : interior (Renorm.filled (P (γ 0)) W) = ∅) :
    AnalyticAt ℂ (fun t ↦ label P H₀ (γ t).1 (γ t).2) 0 := by
  have y := marked_family d l o m u v
  obtain ⟨Y,h,j⟩ := y.conjugacy (by rw [d.filled_eq];exact e)
  have i := mem_ball_self (x:=(0:ℂ)) l
  have a := u 0 i
  obtain ⟨B,_,_,s,w⟩ := a.coefficient
  obtain ⟨_,_,q,b⟩ := normalized_data B p s w
  have f := y.cell 0 i
  have c : Renorm.filled (P (γ 0)) (W ∩ P (γ 0) ⁻¹' T) ⊆ closedBall (0:ℂ) R :=
    fun z k ↦ mem_closedBall_zero_iff.mpr (a.bound z ((k 0).1)).le
  apply blend_dependence h l f.ql.compact.measurableSet c p s (P (γ 0) 0)
  intro t g C eq supp
  have n := u t g
  exact solve_blend a.disk n.disk a.straight n.straight (j t g).1 h g f.connected q
    (j t g).2 b (n.oriented p).2 p eq supp

/-- Full local regularity. Over attracting labels use the multiplier.
For the remaining interior labels lift the motion of the escaping set. -/
theorem regularity : Corridor.Regularity := by
  apply axes_regular
  intro P D W T S Φ J H₀ R k q d p _ _ m v e
  apply HybridDisk.axes
  intro γ h a
  have i := a.continuousAt.tendsto
  rw [h] at i
  obtain ⟨r,l,b⟩ := Metric.mem_nhds_iff.mp
    (a.eventually_analyticAt.and (i.eventually (m.and v)))
  exact empty_line d p l (fun _ j ↦ (b j).1) (fun _ j ↦ (b j).2.1.1)
    (fun _ j ↦ (b j).2.1.2) (fun _ j ↦ (b j).2.2) (by rwa [h])

open Outside
variable {n : ℕ}

/-- Pullback of a null set of straightened parameters, on the full
input disk with no regularity or transversality assumption. -/
theorem null_pullback (r₀ : 0 < r) (o : IsOpen U) (v : IsOpen V)
    (k : IsCompact (closure U)) (j : closure U ⊆ V)
    (s : ∀ c ∈ ball a r, closure (source (n+1) U V c) ⊆ U ∧
      Renorm.QuadraticLike ((quad c)^[n+1]) (source (n+1) U V c) V) :
    ∃ χ : ℂ → ℂ,
      (∀ c ∈ ball a r, ∃ H : ℂ ≃ₜ ℂ,
        Principal ((quad c)^[n+1]) (source (n+1) U V c) (χ c) H) ∧
      (∀ T : Set ℂ, volume T = 0 →
        volume {c | c ∈ ball a r ∧ (0:ℂ) ∈ little (n+1) U V c ∧ χ c ∈ T} = 0) :=
  regular_disk regularity r₀ o v k j s

/-- Fixed-target local straightening, with the exact goal quantifiers.
The original radius works. -/
theorem fixed_target :
    ∀ (n : ℕ), 0 < n →
    ∀ (c₀ : ℂ) (δ : ℝ) (V_s U_buf : Set ℂ),
      0 < δ → IsOpen V_s → IsConnected V_s → IsConnected V_sᶜ →
      IsOpen U_buf → IsCompact (closure U_buf) → closure U_buf ⊆ V_s →
      0 ∈ MandelbrotArea.Periods.Renorm.filled ((MandelbrotArea.quad c₀)^[n + 1])
            (U_buf ∩ ((MandelbrotArea.quad c₀)^[n + 1]) ⁻¹' V_s) →
      (∀ c ∈ Metric.ball c₀ δ,
        closure (U_buf ∩ ((MandelbrotArea.quad c)^[n + 1]) ⁻¹' V_s) ⊆ U_buf ∧
        MandelbrotArea.Periods.Renorm.QuadraticLike ((MandelbrotArea.quad c)^[n + 1])
          (U_buf ∩ ((MandelbrotArea.quad c)^[n + 1]) ⁻¹' V_s) V_s) →
      ∃ (δ' : ℝ) (χ : ℂ → ℂ), 0 < δ' ∧ δ' ≤ δ ∧
        (∀ c ∈ Metric.ball c₀ δ',
          0 ∈ MandelbrotArea.Periods.Renorm.filled ((MandelbrotArea.quad c)^[n + 1])
                (U_buf ∩ ((MandelbrotArea.quad c)^[n + 1]) ⁻¹' V_s) →
          MandelbrotArea.Periods.Renorm.HybridStraightening ((MandelbrotArea.quad c)^[n + 1])
            (U_buf ∩ ((MandelbrotArea.quad c)^[n + 1]) ⁻¹' V_s) V_s (χ c)) ∧
        (∀ S : Set ℂ, MeasureTheory.volume S = 0 →
          MeasureTheory.volume
            ({c : ℂ | c ∈ Metric.ball c₀ δ' ∧
              0 ∈ MandelbrotArea.Periods.Renorm.filled ((MandelbrotArea.quad c)^[n + 1])
                    (U_buf ∩ ((MandelbrotArea.quad c)^[n + 1]) ⁻¹' V_s) ∧
              χ c ∈ S}) = 0) := by
  intro n _ c₀ δ V U h o _ _ b k j _ s
  obtain ⟨χ,v,w⟩ := null_pullback (n:=n) (a:=c₀) h b o k j s
  refine ⟨δ,χ,h,le_rfl,?_,w⟩
  intro c i _
  obtain ⟨H,p⟩ := v c i
  obtain ⟨D,l,m,r,e⟩ := p.near
  exact ⟨(s c i).2,H,D,l,m,r,p.zero,p.conformal,e,p.image⟩

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.empty_line
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.regularity
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.null_pullback
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.fixed_target
