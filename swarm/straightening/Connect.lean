import Retain
import MandelbrotArea.PrincipalSurgeryEscape

open Set Filter MeasureTheory Metric Function
open scoped Topology ENNReal Real Classical

namespace MandelbrotArea.Periods.Parapuzzle.Gluing
open Renorm
open Quasiconformal.Beltrami Quasiconformal.Cauchy Quasiconformal.BeurlingLp
open Quasiconformal.HolomorphicBeltrami

noncomputable section
variable {f : ℂ → ℂ} {U V : Set ℂ} {w : ℂ} {h : ℂ ≃ₜ ℂ}

lemma translate (s : QuadraticLike f U V) :
    Quasiconformal.Straightening.QuadraticLike f U V := by
  obtain ⟨a,b,t,k,r,e⟩ := s.degree_two
  exact ⟨s.open_source,s.open_target,s.relatively_compact,s.inside,s.analytic,s.maps,
    s.proper,a,b,⟨t.analytic,t.bij,t.openImage⟩,⟨k.analytic,k.bij,k.openImage⟩,r,e⟩

lemma principal_solution (B : BeltramiL2) {R : ℝ} {b : ℂ}
    (p : 0 < R) (k : ∀ z ∉ closedBall (0:ℂ) R, B.μ z = 0)
    (i : ∀ z ∈ filled f U, B.μ z = 0)
    (t : ∀ z, h z = z + cauchyTransform (B.solution : ℂ → ℂ) z + b) :
    MomentDbar.PrincipalOn h (filled f U) := by
  have e := Eventually.of_forall (f:=ae volume) k
  obtain ⟨r,g,l,o,m,a,_⟩ := beltrami_global_holomorphic_motion B p e
  obtain ⟨q,u,_,_,d⟩ := beltrami_solution_exists_memLp_gt_two B
    measurableSet_closedBall (isCompact_closedBall _ _).measure_lt_top.ne e
  have y (S : Set ℂ) (v : ∀ z ∈ S, B.μ z = 0) :
      ∀ᵐ z ∂volume, z ∈ S → B.solution z = 0 := by
    filter_upwards [B.solution_ae_eq] with z j x
    rw [j,v z x,zero_mul]
  have h₀ := supported_integrable (R:=R) (Lp.memLp B.solution) (y _ k)
  exact MomentDbar.principal_of_motion (b:=b) l o a m
    (fun z ↦ by rw [m,t]) h₀ u d (y _ i)

theorem realize (s : QuadraticLike f U V) :
    ∃ (w : ℂ) (h : ℂ ≃ₜ ℂ), Principal f U w h := by
  obtain ⟨w,h,D,B,R,b,Φ,o,k,j,z,m,q,p,l,t,_,a,y⟩ :=
    Quasiconformal.Straightening.retained (translate s)
  have v : MomentDbar.PrincipalOn h (filled f U) := principal_solution B p l t a
  exact ⟨w,h,z,v,m,⟨D,o,k,j,q⟩,image_eq s.compact k j q Φ.continuous y⟩

/-- Pointwise straightening on all the specified source domains with
no constant open disk on the connectedness locus. This is an existence
statement with no hypotheses on individual charts. -/
theorem on_family {a : ℂ} {n : ℕ} {r : ℝ}
    (p : 0 < n) (o : IsOpen U) (v : IsOpen V) (j : closure U ⊆ V)
    (s : ∀ c ∈ ball a r, closure (Outside.source n U V c) ⊆ U ∧
      QuadraticLike ((quad c)^[n]) (Outside.source n U V c) V) :
    ∃ χ : ℂ → ℂ,
      (∀ c ∈ ball a r, ∃ H : ℂ ≃ₜ ℂ, Principal ((quad c)^[n]) (Outside.source n U V c) (χ c) H) ∧
      (∀ c ∈ ball a r, χ c ∈ M ↔ (0:ℂ) ∈ Outside.little n U V c) ∧
      (∀ c ∈ ball a r, ∀ w ∈ M, ¬∀ᶠ b in 𝓝 c, χ b = w) ∧
      (∀ X : Set ℂ, X ⊆ ball a r → (∀ c ∈ X, (0:ℂ) ∈ Outside.little n U V c) →
        (∀ c ∈ X, Interpolates χ X M c) →
        ∀ T : Set ℂ, volume T = 0 → volume (X ∩ χ ⁻¹' T) = 0) := by
  classical
  have u (c : ℂ) : ∃ b : ℂ, c ∈ ball a r →
      ∃ H : ℂ ≃ₜ ℂ, Principal ((quad c)^[n]) (Outside.source n U V c) b H := by
    by_cases i : c ∈ ball a r
    · obtain ⟨b,H,k⟩ := realize (s c i).2
      exact ⟨b,fun _ ↦ ⟨H,k⟩⟩
    exact ⟨0,fun l ↦ (i l).elim⟩
  choose χ d using u
  have mem (c) (i : c ∈ ball a r) : χ c ∈ M ↔ (0:ℂ) ∈ Outside.little n U V c := by
    obtain ⟨H,k⟩ := d c i
    exact k.critical
  have y (c) (i : c ∈ ball a r) (k : (0:ℂ) ∈ Outside.little n U V c) :
      Rim.Straight n U V c (χ c) := by
    obtain ⟨H,t⟩ := d c i
    exact t.straight (s c i).1 (s c i).2 k
  refine ⟨χ,d,mem,?_,?_⟩
  · intro c i w t b
    apply Rim.no_constant (a:=c) (w:=w) p o v j
    filter_upwards [b,isOpen_ball.eventually_mem i] with z e l
    rw [← e]
    exact y z l ((mem z l).mp (e.symm ▸ t))
  intro X b k l T t
  exact Rim.pullback p o v j (fun c i ↦ y c (b i) (k c i)) l t

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.realize
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.on_family
