module

public import MandelbrotArea.ReturnFrameBasic
public import MandelbrotArea.ReturnFrameShrink
import MandelbrotArea.ReturnFrameInterior
import MandelbrotArea.ReturnFrameOrbit
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Persistence of the collar and marked itinerary after shrinking
-/

open Set Filter Function Metric MeasureTheory Polynomial
open scoped Topology Real Classical ComplexConjugate

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section

variable {m n : ℕ} {x : ℂ} {t : ℝ} {ψ φ g : ℂ → ℂ}
  {b : Sizes} {ι : Type*} {P Q : ι → ℂ → ℂ} {X : ι → ℂ}

private lemma visits_persist {F : Filter ι} (a : DiskMap g (g '' disk))
    (q : t ≤ 1) (l : Tendsto X F (𝓝 x))
    (c : TendstoLocallyUniformlyOn P g F disk) (p : ∀ᶠ i in F, AnalyticOnNhd ℂ (P i) disk)
    (v : ∀ j ≤ n, (mark m j).eval x ∈ g '' ball 0 t) :
    ∀ᶠ i in F, ∀ j ≤ n, (mark m j).eval (X i) ∈ P i '' ball 0 t := by
  have o := a.openImage _ isOpen_ball (ball_subset_ball q)
  refine (eventually_all_finite (finite_Iic n)).mpr ?_
  intro j hj
  obtain ⟨r,rp,s⟩ := nhds_basis_closedBall.mem_iff.mp (o.mem_nhds (v j hj))
  have z : Tendsto (fun i ↦ (mark m j).eval (X i)) F (𝓝 ((mark m j).eval x)) :=
    ((mark m j).continuous.continuousAt (x := x)).tendsto.comp l
  filter_upwards [compact_inside a c p q (isCompact_closedBall _ _) s,
    z.eventually (closedBall_mem_nhds _ rp)] with i sub hi
  exact sub hi

/-- An extra shrink puts the closed moving source inside the specified
target subdisk and keeps every marked point in the open moving source. -/
public theorem nesting_estimates (u : Ultrafilter ι) (h : Strict b m n x ψ φ)
    (p : 0 < t) (q : t < 1) (l : Tendsto X (u : Filter ι) (𝓝 x))
    (s : closure (ψ '' disk) ⊆ φ '' ball 0 (t^2 * (t^2 * b.r^2)))
    (v : ∀ j ≤ n, (mark m j).eval x ∈ ψ '' ball 0 (t*t))
    (w : ∀ᶠ i in (u : Filter ι), DiskMap (P i) (P i '' disk) ∧ DiskMap (Q i) (Q i '' disk))
    (c : TendstoLocallyUniformlyOn P g (u : Filter ι) disk)
    (d : TendstoLocallyUniformlyOn Q (shrink φ (t^2)) (u : Filter ι) disk)
    (a : DiskMap g (g '' disk)) (e : ∀ r ≤ 1, g '' ball 0 r = ψ '' ball 0 (t*r)) :
    ∀ᶠ i in (u : Filter ι), closure (shrink (P i) t '' disk) ⊆
      shrink (Q i) (t^2) '' ball 0 (b.r^2) ∧
      ∀ j ≤ n, (mark m j).eval (X i) ∈ shrink (P i) t '' disk := by
  have tp := sq_pos_of_pos p
  have tq : t^2 < 1 := pow_lt_one₀ p.le q (by decide)
  have sub : g '' closedBall 0 t ⊆ shrink φ (t^2) '' ball 0 (t^2 * b.r^2) := by
    rw [shrink_image φ tp]
    refine (image_mono (closedBall_subset_ball q)).trans ?_
    rw [e 1 le_rfl,mul_one]
    exact (image_mono (ball_subset_ball q.le)).trans (subset_closure.trans s)
  have keep := moving_inside u (shrink_chart h.base.target tp tq) d
    (w.mono fun _ k ↦ k.2.analytic) c a.analytic.continuousOn
    ((mul_le_of_le_one_left (sq_nonneg b.r) tq.le).trans b.small.le) q sub
  have marks := visits_persist (m := m) (n := n) a q.le l c
    (w.mono fun _ k ↦ k.1.analytic) (by rw [e t q.le]; exact v)
  filter_upwards [w,keep,marks] with i wi ki mi
  constructor
  · rw [shrink_image (Q i) tp]
    exact (shrink_closure wi.1.analytic.continuousOn p q).trans ki
  · rw [shrink_disk (P i) p]
    exact mi

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
