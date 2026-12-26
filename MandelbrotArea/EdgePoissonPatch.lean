module

public import MandelbrotArea.EdgePoissonBasic
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Local logarithmic modulus on a disk across the edge

Patch the norm by one below the real line, then take its logarithm
on a smaller disk of positivity.
-/

open Set Filter Function Metric MeasureTheory MandelbrotArea.Periods.Parapuzzle
open scoped Topology Real Classical ComplexConjugate unitInterval

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section

variable {ε : ℝ} {f : ℂ → ℂ} {x : ℂ}

public theorem patch_norm (p : 0 < ε) (a : ContinuousOn f (band ε))
    (d : ∀ z : ℂ, z.im = 0 → Tendsto (fun w => ‖f w‖) (𝓝[band ε] z) (𝓝 1))
    (i : x.im = 0) :
    ∃ R : ℝ, 0 < R ∧ R < ε ∧ ∃ h : ℂ → ℝ,
      ContinuousOn h (closedBall 0 R) ∧
      (∀ z ∈ closedBall (0:ℂ) R, 0 < z.im → Real.exp (h z) = ‖f (x+z)‖) ∧
      ∀ z ∈ closedBall (0:ℂ) R, z.im ≤ 0 → h z = 0 := by
  let g (z : ℂ) := if 0 < z.im then ‖f z‖ else 1
  have c : ContinuousOn g {z : ℂ | z.im < ε} := by
    have sub : {z : ℂ | z.im < ε} ∩ {z : ℂ | 0 < z.im} ⊆ band ε :=
      fun _ h => ⟨h.2,h.1⟩
    refine ContinuousOn.if' ?_ ?_ (a.norm.mono sub) continuousOn_const
    · intro z hz
      rw [Complex.frontier_setOfPred_lt_im] at hz
      have e : z.im = 0 := hz.2
      rw [ite_eq_right (not_lt.mpr e.le)]
      exact (d z e).mono_left (nhdsWithin_mono _ sub)
    · intro z hz
      rw [Complex.frontier_setOfPred_lt_im] at hz
      have e : z.im = 0 := hz.2
      rw [ite_eq_right (not_lt.mpr e.le)]
      exact tendsto_const_nhds
  have shift : ContinuousOn (fun z => g (x+z)) (ball (0:ℂ) ε) := by
    refine c.comp (continuousOn_const.add continuousOn_id) ?_
    intro z hz
    have l := (Complex.im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    simpa [i] using l
  have pos : 0 < g (x + 0) := by simp [g,i]
  have near : ∀ᶠ z in 𝓝 (0:ℂ), 0 < g (x+z) :=
    (shift.continuousAt (ball_mem_nhds _ p)).eventually (lt_mem_nhds pos)
  obtain ⟨δ,t,b⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨R,r,q⟩ := exists_between (lt_min p t)
  have inside : closedBall (0:ℂ) R ⊆ ball 0 ε := closedBall_subset_ball (lt_min_iff.mp q).1
  have positive (z) (hz : z ∈ closedBall (0:ℂ) R) : 0 < g (x+z) :=
    b (closedBall_subset_ball (lt_min_iff.mp q).2 hz)
  refine ⟨R,r,(lt_min_iff.mp q).1,fun z => Real.log (g (x+z)),
    (shift.mono inside).log (fun z hz => (positive z hz).ne'),?_,?_⟩
  · intro z hz u
    rw [Real.exp_log (positive z hz)]
    simp [g,i,u]
  intro z _ u
  simp [g,i,not_lt.mpr u]

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
