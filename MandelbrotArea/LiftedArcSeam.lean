module

public import MandelbrotArea.LiftedArcBasic

/-!
# Agreement of the boundary formula with each local reflection
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {U : Set ℂ} {x z : ℂ} {R ε : ℝ} {P C u g : ℂ → ℂ}

private lemma conj_in_ball (i : x ∈ axis) (j : z ∈ ball x R) : conj z ∈ ball x R := by
  have e : conj x = x := Complex.ext (by simp) (by simp [show x.im = 0 from i])
  have h := Complex.dist_conj_conj z x
  rw [e] at h
  exact mem_ball.mpr (h.trans_lt (mem_ball.mp j))

public theorem Across.seam_eqOn (d : Across x R u g) (i : x ∈ axis) (t : R < ε) :
    EqOn (seam ε u) g (ball x R) := by
  intro z j
  rcases lt_trichotomy z.im 0 with b|e|a
  · have a : 0 < (conj z).im := by simpa using b
    rw [seam,ite_eq_right (not_lt.mpr b.le),ite_eq_left b,
      ← d.agree _ (conj_in_ball i j) a]
    exact inv_eq_of_mul_eq_one_left (d.reflect _ j)
  · rw [seam,ite_eq_right (not_lt.mpr e.le),ite_eq_right (not_lt.mpr e.ge)]
    have := mem_closure_iff_nhdsWithin_neBot.mp (band_near (d.pos.trans t) e)
    apply Tendsto.limUnder_eq
    apply (d.analytic z j).continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds j)]
      with w h l
    exact d.agree w l h.1
  rw [seam,ite_eq_left a,d.agree z j a]

public theorem Port.bank (k : Port U C R ε) (p : Projection U P)
    (l : Raises P (C ∘ wind) (band ε) u) : Bank ε (seam ε u) := by
  refine ⟨k.thick,?_,?_,?_,?_,?_⟩
  · intro z j
    rw [seam_eq u ε j]
    exact l.into j
  all_goals
    intro x i
    obtain ⟨r,t,g,d⟩ := k.reflect p l (x := x) i
    have h := d.seam_eqOn i t
  · exact (d.analytic x (mem_ball_self d.pos)).congr
      (h.symm.eventuallyEq_of_mem (ball_mem_nhds _ d.pos))
  · rw [h (mem_ball_self d.pos)]
    exact d.edge (mem_ball_self d.pos) i
  · filter_upwards [ball_mem_nhds x d.pos] with z j a
    rw [h j]
    exact d.outside i t l.into j a
  filter_upwards [ball_mem_nhds x d.pos] with z j
  rw [h j,h (conj_in_ball i j)]
  exact d.reflect z j

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
