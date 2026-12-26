module

public import MandelbrotArea.ReturnFrameBasic
public import MandelbrotArea.ReturnFrameLift
public import MandelbrotArea.StationaryMontel
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Compact limits of the lifted source charts

Only the target moves by a prescribed translation. Choose an arbitrary
lift of each target and pass to a common ultrafilter limit to retain the
quadratic equation without any sign choice along the parameter set.
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j k N : ℕ} {D E V U : Set ℂ} {x y z a c : ℂ} {L δ r σ : ℝ}
  {ψ φ g f : ℂ → ℂ}
variable {b : Sizes} {ι : Type*} {F : Filter ι} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

/-- The translation tends uniformly to zero on the disk. -/
public theorem moving_converges (m : ℕ) (φ : ℂ → ℂ) (r : ℝ) (l : Tendsto X F (𝓝 x)) :
    TendstoLocallyUniformlyOn (fun i ↦ moving m φ r x (X i)) (fun z ↦ φ ((r:ℂ)*z))
      F disk := by
  have t := ((mark m 1).continuous.continuousAt (x := x)).tendsto.comp l
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε e ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp t ε e] with i hi z _
  simpa only [moving,dist_comm (φ _),dist_eq_norm,add_sub_cancel_left,comp_apply] using hi

/-- A limit of choices of source charts for the moving targets, still
satisfying the equation at the limiting parameter. -/
public theorem moving_limits (u : Ultrafilter ι) (h : Strict b m n x ψ φ)
    (p : 0 < r) (q : r < 1) (l : Tendsto X (u : Filter ι) (𝓝 x)) :
    ∃ (P : ι → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ᶠ i in (u : Filter ι), DiskMap (P i) (P i '' disk) ∧ P i 0 = 0 ∧
        ∀ w ∈ disk, normalized m (X i) (P i w) = moving m φ r x (X i) (w^2)) ∧
      TendstoLocallyUniformlyOn P g (u : Filter ι) disk ∧
      Tendsto (fun i ↦ ‖deriv (P i) 0‖) (u : Filter ι) (𝓝 ‖deriv g 0‖) ∧
      AnalyticOnNhd ℂ g disk ∧ g 0 = 0 ∧
      ∀ w ∈ disk, normalized m x (g w) = φ ((r:ℂ)*w^2) := by
  obtain ⟨C,lifts⟩ := moving_lift h p q
  let good (i : ι) (χ : ℂ → ℂ) :=
    DiskMap χ (χ '' disk) ∧ χ 0 = 0 ∧
    (∀ w ∈ disk, normalized m (X i) (χ w) = moving m φ r x (X i) (w^2)) ∧
    ∀ w ∈ disk, ‖χ w‖ ≤ C
  let P (i : ι) := Classical.epsilon (good i)
  have a : ∀ᶠ i in (u : Filter ι), good i (P i) :=
    (l.eventually lifts).mono fun _ t ↦ Classical.epsilon_spec t
  obtain ⟨g,an,c,d⟩ := Stationary.montel u (F := P) (V := disk) isOpen_ball
    (fun _ _ sub ↦ ⟨C,a.mono (fun _ t ↦
      ⟨t.1.analytic.mono sub,fun _ j ↦ t.2.2.2 _ (sub j)⟩)⟩)
  refine ⟨P,g,a.mono (fun _ t ↦ ⟨t.1,t.2.1,t.2.2.1⟩),c,
    (d.tendsto_at Charts.center_mem).norm,an,?_,?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq (c.tendsto_at Charts.center_mem)
      tendsto_const_nhds (a.mono fun _ t ↦ t.2.1)
  intro w j
  exact tendsto_nhds_unique_of_eventuallyEq (normalized_tendsto m h.base.ne l (c.tendsto_at j))
    ((moving_converges m φ r l).tendsto_at (disk_square j)) (a.mono fun _ t ↦ t.2.2.1 w j)

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
