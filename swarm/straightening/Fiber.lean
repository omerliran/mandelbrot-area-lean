import Spatial
import MandelbrotArea.ExteriorSquareCut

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


/-- Transport the pointwise equation by the local commuting relation.
Only the derivative of the target return needs to be cancelled. -/
lemma inward (d : DifferentiableAt ℂ f x) (c : DifferentiableAt ℂ g (G x))
    (v : deriv g (G x) ≠ 0)
    (i : DifferentiableAt ℝ G x) (j : DifferentiableAt ℝ G (f x))
    (s : Slope G μ (f x))
    (n : μ (f x) * conj (deriv f x) = μ x * deriv f x)
    (l : ∀ᶠ y in 𝓝 x, G (f y) = g (G y)) : Slope G μ x := by
  have e : ((G : ℂ → ℂ) ∘ f) =ᶠ[𝓝 x] g ∘ G := l
  have y : wirtDz ((G : ℂ → ℂ) ∘ f) x = wirtDz (g ∘ G) x := by
    rw [wirtDz,wirtDz,e.fderiv_eq]
  have z : wirtDbar ((G : ℂ → ℂ) ∘ f) x = wirtDbar (g ∘ G) x := by
    rw [wirtDbar,wirtDbar,e.fderiv_eq]
  obtain ⟨m,o⟩ := wirt_chain_rule (d.restrictScalars ℝ) j
  obtain ⟨h,k⟩ := wirt_chain_rule i (c.restrictScalars ℝ)
  unfold Slope at s ⊢
  simp only [m,o,h,k,wirtDz_eq_deriv_of_differentiableAt d,
    wirtDz_eq_deriv_of_differentiableAt c,wirtDbar_eq_zero_of_differentiableAt d,
    wirtDbar_eq_zero_of_differentiableAt c,map_zero,mul_zero,zero_mul,add_zero,zero_add,s] at y z
  apply mul_left_cancel₀ v
  rw [← z,mul_left_comm _ (μ x),← y]
  linear_combination wirtDz G (f x) * n


lemma fits_slope (q : Renorm.QuadraticLike f U U₁)
    (r : Renorm.QuadraticLike g V U₂)
    (d : Frame f U S Φ.toHomeomorph) (e : Frame g V T Ψ.toHomeomorph)
    (l : ∀ z, A z = Ψ.toHomeomorph.symm (Φ z))
    (h : Fits f g S Φ.toHomeomorph Ψ.toHomeomorph G)
    (c : Change G (Renorm.filled f U)) :
    ∀ᵐ z ∂volume, Slope G (pull f S A) z := by
  have i := subset_closure.trans d.compact
  have j := subset_closure.trans e.compact
  apply through q d
  · have a : ∀ᵐ z ∂volume, z ∉ frontier S := ae_iff.mpr (by simp [boundary_zero d])
    filter_upwards [a] with x m t
    have o : x ∉ closure S := fun u ↦ m ⟨u,fun y ↦ t (interior_subset y)⟩
    have w : (G : ℂ → ℂ) =ᶠ[𝓝 x] (A : ℂ → ℂ) := by
      filter_upwards [isClosed_closure.isOpen_compl.eventually_mem o] with z v
      exact (h.out z (fun b ↦ v (subset_closure b))).trans (l z).symm
    unfold Slope
    rw [pull_outside t,beltramiOfDiffeo,div_mul_eq_mul_div]
    have y : wirtDz G x = wirtDz A x := by rw [wirtDz,wirtDz,w.fderiv_eq]
    have z : wirtDbar G x = wirtDbar A x := by rw [wirtDbar,wirtDbar,w.fderiv_eq]
    rw [y,z,mul_div_cancel_right₀ _ (wirtDz_ne_zero_of_diffeo _ _)]
  · obtain ⟨μ,C,t,b⟩ := change_bound c
    have y := b.differentiable G.continuous
    have a : ∀ᵐ x : ℂ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [y,back_ae q y,c.pulls _ a] with x z l₀ k m t
    have u := j ((carries d e h.out x).mpr m)
    exact inward (q.analytic x (i m)).differentiableAt (r.analytic _ u).differentiableAt
      (Trail.regular r u k) z (l₀ (i m)) t
      (dhPullback_invariant_everywhere d.open_disk (subset_univ S)
        (q.analytic.differentiableOn.mono i) (mapsTo_univ f S) m)
      ((d.open_disk.eventually_mem m).mono h.inside)
  filter_upwards [c.conformal] with z t k
  have y : pull f S A z = 0 := dhPullback_zero_on_filled
    (fun n ↦ d.contains (Renorm.Envelope.repeat_filled k n))
  unfold Slope
  rw [wirtDbar_eq_zero_of_differentiableAt (t k),y,zero_mul]


/-- A necessary and sufficient test for a specified label using
the auxiliary solution with fixed exit levels. -/
theorem fit_iff (q : Renorm.QuadraticLike f U U₁)
    (r : Renorm.QuadraticLike g V U₂)
    (d : Frame f U S Φ.toHomeomorph) (e : Frame g V T Ψ.toHomeomorph)
    (m : Model f U S Φ.toHomeomorph H₁ a) (n : Model g V T Ψ.toHomeomorph H₂ b)
    (v : a ∈ M) (u : ∀ᶠ z in cocompact ℂ, Φ z = z)
    (w : ∀ᶠ z in cocompact ℂ, Ψ z = z)
    (l : ∀ z, A z = Ψ.toHomeomorph.symm (Φ z))
    (p : 0 < R) (s : Source f U S A G R) :
    b = a ↔ (∀ z ∉ S, G z = A z) ∧ ∀ z ∈ S, G (f z) = g (G z) := by
  constructor
  · intro t
    subst b
    have i := equal_fits d e m n u w
    let Y := H₁.trans H₂.symm
    have c : Change Y (Renorm.filled f U) :=
      (chart_change (m.chart.chart v)).trans (chart_back (n.chart.chart v))
        (fun _ a ↦ ((m.chart.chart v).member _).mpr a)
    have b₀ : Tendsto (fun z ↦ Y z - z) (cocompact ℂ) (𝓝 0) := by
      have k : Tendsto (Y : ℂ → ℂ) (cocompact ℂ) (cocompact ℂ) := Y.map_cocompact.le
      have a₀ := m.normalized.sub (n.normalized.comp k)
      rw [sub_zero] at a₀
      apply a₀.congr
      intro z
      change H₁ z - z - (H₂ (H₂.symm (H₁ z)) - Y z) = Y z - z
      rw [H₂.apply_symm_apply]
      ring
    have y : G = Y := normalized_unique s.principal c s.normalized b₀ (s.slope p)
      (fits_slope q r d e l i c)
    rw [y]
    exact ⟨fun z h ↦ (i.out z h).trans (l z).symm,i.inside⟩
  rintro ⟨o,h⟩
  have i : Fits f g S Φ.toHomeomorph Ψ.toHomeomorph G :=
    ⟨fun z k ↦ (o z k).trans (l z),h⟩
  exact (i.equal q d e m n v s.principal).symm


variable {H₀ : ℂ × ℂ → ℂ ≃ₜ ℂ}

def label (P : ℂ × ℂ → ℂ → ℂ) (H₀ : ℂ × ℂ → ℂ ≃ₜ ℂ) (x y : ℂ) :=
  H₀ (x,y) (P (x,y) 0)

lemma Marking.far (m : Marking P W T S Φ J H₀ R k t) :
    ∀ᶠ z in cocompact ℂ, (Φ.comp (inverse (J t))) z = z := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)] with z i
  exact relative_fixed (standing m.outside t) m.varying z i

/-- Every connected label fiber is cut out by analytic equations
on one common bidisk, without any continuity hypothesis on the label. -/
theorem marking_equations (d : Region P D W T) (r : 0 < R)
    (h : ∀ᶠ t in 𝓝 q, t ∈ D ∧ Marking P W T S Φ J H₀ R k t)
    (v : label P H₀ q.1 q.2 ∈ M) :
    CutAt (Fiber (label P H₀) (label P H₀ q.1 q.2)) q.1 q.2 := by
  obtain ⟨m,b⟩ := h.self_of_nhds
  have s := b.disk.compact.trans inter_subset_left
  obtain ⟨L,E,o,j,l,y,a⟩ := fixed_plane (d.fiber _ m) b.disk.open_disk
    (subset_closure.trans b.disk.compact) b.disk.contains r
    (fun z u ↦ b.bound _ (s (subset_closure u))) (h.mono fun _ i ↦ i.2.varying)
  apply AccessPlane.cut (J₀:=fun t z ↦ ((J t).comp (inverse (J q))) z)
    d m s o j l y
  filter_upwards [h,o.eventually_mem j] with t i e
  refine ⟨fun z ↦ i.2.varying.point ((inverse (J q)) z),?_⟩
  apply fit_iff (d.fiber _ m) (d.fiber _ i.1) b.disk i.2.disk b.straight i.2.straight v
    b.far i.2.far _ r (a _ e)
  intro z
  change J t ((J q).toHomeomorph.symm z) =
    J t (Φ.toHomeomorph.symm (Φ ((J q).toHomeomorph.symm z)))
  rw [Φ.toHomeomorph.symm_apply_apply]

theorem analytic_fibers (d : Region P D W T) (m : p ∈ D)
    (h : (0:ℂ) ∈ Renorm.filled (P p) W) :
    ∃ (S : Set ℂ) (Φ : OriPresDiffeo) (J : ℂ × ℂ → OriPresDiffeo)
        (H : ℂ × ℂ → ℂ ≃ₜ ℂ) (R k : ℝ), 2 < R ∧ 0 ≤ k ∧ k < 1 ∧
        ∀ᶠ t in 𝓝 p, t ∈ D ∧ Marking P W T S Φ J H R k t ∧
          (label P H t.1 t.2 ∈ M →
            CutAt (Fiber (label P H) (label P H t.1 t.2)) t.1 t.2) := by
  obtain ⟨S,Φ,J,H,R,k,b,i,j,u⟩ := markings d m h
  refine ⟨S,Φ,J,H,R,k,b,i,j,?_⟩
  filter_upwards [u,u.eventually_nhds] with t a v
  exact ⟨a.1,a.2,marking_equations d (by linarith) v⟩

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.fit_iff
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.marking_equations
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.analytic_fibers
