module

public import MandelbrotArea.ReturnFrameBasic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.ClusterPt

/-!
# Convergence of the images in the physical plane

A polynomial iterate is jointly continuous in parameter and input.
This passes local uniform convergence of charts to the corresponding
levels of the tower, including the rescaling into physical coordinates.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

public lemma frame_iterate_analytic (m i : ℕ) (x : ℂ) (s : AnalyticOnNhd ℂ ψ disk) :
    AnalyticOnNhd ℂ ((quad x)^[i] ∘ physical m x ∘ ψ) disk := by
  intro z h
  exact (iterate_entire x i _ (mem_univ _)).comp (s z h).div_const

public lemma frame_iterate_limit (m i : ℕ) (u : Tendsto X F (𝓝 x)) (v : dyn x m ≠ 0)
    (s : AnalyticOnNhd ℂ ψ disk) (c : TendstoLocallyUniformlyOn P ψ F disk) :
    TendstoLocallyUniformlyOn (fun a ↦ (quad (X a))^[i] ∘ physical m (X a) ∘ P a)
      ((quad x)^[i] ∘ physical m x ∘ ψ) F disk := by
  have op : IsOpen disk := isOpen_ball
  refine op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun z hz ↦ ?_
  let l := F ×ˢ 𝓝 z
  have base : Tendsto (fun y : ι × ℂ ↦ ψ y.2) l (𝓝 (ψ z)) :=
    (s z hz).continuousAt.tendsto.comp tendsto_snd
  have move : Tendsto (fun y : ι × ℂ ↦ P y.1 y.2) l (𝓝 (ψ z)) :=
    base.congr_uniformity (op.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp c z hz)
  have param : Tendsto (fun y : ι × ℂ ↦ X y.1) l (𝓝 x) := u.comp tendsto_fst
  have d : Tendsto (fun y : ι × ℂ ↦ dyn (X y.1) m) l (𝓝 (dyn x m)) := by
    simpa only [comp_def,eval_scale] using ((scale m).continuous.tendsto x).comp param
  have it : Tendsto (fun y : ι × ℂ ↦ (quad (X y.1))^[i] (physical m (X y.1) (P y.1 y.2))) l
      (𝓝 ((quad x)^[i] (physical m x (ψ z)))) := by
    induction i with
    | zero => exact move.div d v
    | succ i ih =>
      simp only [iterate_succ_apply',quad]
      exact (ih.pow 2).add param
  have fixed := (frame_iterate_analytic m i x s z hz).continuousAt.tendsto
  exact ((fixed.comp tendsto_snd).prodMk_nhds it).mono_right (nhds_le_uniformity _)

public lemma frame_iterate_nonconstant (i : ℕ) (v : dyn x m ≠ 0)
    (s : DiskMap ψ (ψ '' disk)) (hz : z ∈ disk) :
    ¬ ((quad x)^[i] ∘ physical m x ∘ ψ) =ᶠ[𝓝 z]
      fun _ ↦ (quad x)^[i] (physical m x (ψ z)) := by
  intro e
  let g := (quad x)^[i] ∘ physical m x ∘ ψ
  have k : {w | g w = g z} ∈ 𝓝 z := e
  obtain ⟨r,p,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hz) k)
  have op : IsOpenMap (physical m x) := by
    rw [show physical m x = (fun z : ℂ ↦ z * (dyn x m)⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _]
    exact (Homeomorph.mulRight₀ _ (inv_ne_zero v)).isOpenMap
  have a : IsOpen (g '' ball z r) := by
    rw [show g = _ from rfl,image_comp,image_comp]
    exact iterate_open _ _ _ (op _ (s.openImage _ isOpen_ball (sub.trans inter_subset_left)))
  have eq : g '' ball z r = {g z} := by
    refine Subset.antisymm (image_subset_iff.mpr fun _ h ↦ (sub h).2) ?_
    exact singleton_subset_iff.mpr (mem_image_of_mem _ (mem_ball_self p))
  rw [eq] at a
  exact not_isOpen_singleton _ a

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
