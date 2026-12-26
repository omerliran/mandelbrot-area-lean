module

public import MandelbrotArea.BoundaryTrailBasic
import MandelbrotArea.ReturnFrameImages
import MandelbrotArea.CommonReturnAlong
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A stable first exit on an interior source disk
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n i j J : ℕ} {x : ℂ} {r : ℝ} {ψ φ : ℂ → ℂ} {b : Sizes}
  {P : ℂ → ℂ → ℂ}

/-- When an exit mark misses the closed subdisk and all earlier marks
lie in the open subdisk, the first exit time persists. -/
private lemma move_failure (u : Ultrafilter ℂ) (l : (u : Filter ℂ) ≤ 𝓝 x)
    (a : DiskMap ψ (ψ '' disk))
    (p : ∀ᶠ y in (u : Filter ℂ), DiskMap (P y) (P y '' disk))
    (d : TendstoLocallyUniformlyOn P ψ (u : Filter ℂ) disk) (q : r < 1)
    (v : FirstOut m x (ψ '' ball 0 r) j)
    (f : (mark m j).eval x ∉ ψ '' closedBall 0 r) :
    ∀ᶠ y in (u : Filter ℂ), FirstOut m y (P y '' ball 0 r) j := by
  have t (i : ℕ) : Tendsto (fun y ↦ (mark m i).eval y) (u : Filter ℂ) (𝓝 ((mark m i).eval x)) :=
    ((mark m i).continuous.continuousAt (x := x)).tendsto.mono_left l
  have before : ∀ᶠ y in (u : Filter ℂ), ∀ i < j, (mark m i).eval y ∈ P y '' ball 0 r := by
    refine (eventually_all_finite (finite_Iio j)).mpr ?_
    intro i hi
    have mem : (mark m i).eval x ∈ ψ '' disk :=
      image_mono (ball_subset_ball q.le) (v.before i hi)
    have small : invFunOn ψ disk ((mark m i).eval x) ∈ ball 0 r := by
      obtain ⟨z,hz,eq⟩ := v.before i hi
      rw [← eq,a.bij.invOn_invFunOn.1 (ball_subset_ball q.le hz)]
      exact hz
    obtain ⟨in_disk,limit⟩ := inverse_move a p d mem (t i)
    filter_upwards [in_disk,limit.eventually_mem (isOpen_ball.mem_nhds small)] with y hy sy
    exact ⟨_,sy,invFunOn_eq hy⟩
  have out : ∀ᶠ y in (u : Filter ℂ), (mark m j).eval y ∉ P y '' closedBall 0 r :=
    Ultrafilter.eventually_not.mpr fun w ↦ f (subdisk_limit u q a.analytic.continuousOn d (t j) w)
  filter_upwards [before,out] with y hy sy
  exact ⟨hy,fun v ↦ sy (image_mono ball_subset_closedBall v)⟩

/-- Avoid the finitely many inverse radii through time `n + J`.
The first exit is then a strict failure on the chosen closed subdisk. -/
public theorem stable_failure (u : Ultrafilter ℂ) (l : (u : Filter ℂ) ≤ 𝓝 x)
    (h : Weak b m n x ψ φ) (e : Exits m n J x ψ)
    (p : ∀ᶠ y in (u : Filter ℂ), DiskMap (P y) (P y '' disk))
    (d : TendstoLocallyUniformlyOn P ψ (u : Filter ℂ) disk) :
    ∃ r : ℝ, b.r < r ∧ r < 1 ∧ ∃ j : ℕ, n ≤ j ∧
      FirstOut m x (ψ '' ball 0 r) j ∧
      ∀ᶠ y in (u : Filter ℂ), FirstOut m y (P y '' ball 0 r) j := by
  let radius := fun i ↦ ‖invFunOn ψ disk ((mark m i).eval x)‖
  obtain ⟨r,⟨hr,q⟩,avoid⟩ := (Ioo_infinite b.upper).exists_notMem_finite
    ((finite_Iic (n+J)).image radius)
  obtain ⟨k,hk,bad⟩ := e
  have late : (mark m (n+k)).eval x ∉ ψ '' ball 0 r :=
    fun s ↦ bad (image_mono (ball_subset_ball q.le) s)
  have exists_out : ∃ j, (mark m j).eval x ∉ ψ '' ball 0 r := ⟨n+k,late⟩
  let j := Nat.find exists_out
  have v : FirstOut m x (ψ '' ball 0 r) j :=
    ⟨fun _ hi ↦ not_not.mp (Nat.find_min exists_out hi),Nat.find_spec exists_out⟩
  have low : n ≤ j := le_of_not_gt fun lt ↦
    v.out (image_mono (closedBall_subset_ball hr) (h.early _ lt))
  have high : j ≤ n+J := (Nat.find_min' exists_out late).trans (Nat.add_le_add_left hk n)
  refine ⟨r,hr,q,j,low,v,move_failure u l h.base.source p d q v ?_⟩
  rintro ⟨z,hz,eq⟩
  apply avoid
  refine ⟨j,high,?_⟩
  have le := mem_closedBall_zero_iff.mp hz
  have ge : r ≤ ‖z‖ := le_of_not_gt fun lt ↦ v.out ⟨z,mem_ball_zero_iff.mpr lt,eq⟩
  unfold radius
  rw [← eq,h.base.source.bij.invOn_invFunOn.1 (closedBall_subset_ball q hz)]
  exact le_antisymm le ge

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
