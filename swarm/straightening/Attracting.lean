import Compact
import MandelbrotArea.AttractingLabelSelect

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


/-- Holomorphy for both parameters at an attracting label, independent
of the analytic form taken by the two-parameter return. -/
theorem marking_attracting (d : Region P D W T) (p : 0 < R) (i : 0 ≤ k) (j : k < 1)
    (h : ∀ᶠ t in 𝓝 q, t ∈ D ∧ Marking P W T S Φ J H₀ R k t)
    (a : label P H₀ q.1 q.2 ∈ attracting) :
    AnalyticAt ℂ (uncurry (label P H₀)) q :=
  Sink.attracting_germ d h.self_of_nhds.1 a (h.mono fun _ b ↦ ⟨_,b.2.straight.chart⟩)
    (marking_path d p i j h)

/-- The outstanding case on complex lines concerns only a connected
neighborhood of an all-repelling base quadratic with empty filled interior. -/
theorem axes_regular
    (l : ∀ {P D W T S Φ J H₀ R k q}, Region P D W T → 0 < R → 0 ≤ k → k < 1 →
      (∀ᶠ t in 𝓝 q, t ∈ D ∧ Marking P W T S Φ J H₀ R k t) →
      (∀ᶠ t in 𝓝 q, label P H₀ t.1 t.2 ∈ M) →
      interior (Renorm.filled (P q) W) = ∅ →
      LevelLine.Axes (label P H₀) q) : Regularity := by
  intro P D W T d a m z
  obtain ⟨S,Φ,J,H,R,k,b,i,j,u⟩ := markings d m z
  have p : 0 < R := by linarith
  obtain ⟨r,g,y⟩ := Metric.mem_nhds_iff.mp u.eventually_nhds
  have t (q) (e : q ∈ ball (a,0) r) :
      ∀ᶠ t in 𝓝 q, t ∈ D ∧ Marking P W T S Φ J H R k t := y e
  refine ⟨r,label P H,g,fun _ e ↦ (t _ e).self_of_nhds.1,?_⟩
  refine LevelLine.labels isOpen_ball
    (fun q e ↦ ⟨_,(t _ e).self_of_nhds.2.straight.chart⟩)
    (fun _ e ↦ marking_equations d p (t _ e))
    (fun _ e ↦ marking_cluster d p i j (t _ e)) ?_
  intro q e h
  by_cases v : label P H q.1 q.2 ∈ attracting
  · have c := marking_attracting d p i j (t _ e) v
    exact ⟨c.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,
      c.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl⟩
  apply l d p i j (t _ e)
  · have n := (marking_cluster d p i j (t _ e)).inside h
    filter_upwards [mem_interior_iff_mem_nhds.mp n] with s w
    exact interior_subset w
  have x : Repelling (label P H q.1 q.2) :=
    repelling_of_exceptional ⟨interior_subset h,v⟩ (fun m ↦ (NeutralCycle.boundary m).2 h)
  have c := ((t _ e).self_of_nhds.2.straight.chart.chart (interior_subset h)).image
  have f := Renorm.Recurrence.Fatou.empty_interior (interior_subset h) x
  change interior (Renorm.Julia.body (label P H q.1 q.2)) = ∅ at f
  change H q '' Renorm.filled (P q) (W ∩ P q ⁻¹' T) = Renorm.Julia.body (label P H q.1 q.2) at c
  rw [← c,d.filled_eq,← (H q).image_interior,image_eq_empty] at f
  exact f

end
end MandelbrotArea.Periods.Parapuzzle.Gluing

#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.marking_attracting
#print axioms MandelbrotArea.Periods.Parapuzzle.Gluing.axes_regular
