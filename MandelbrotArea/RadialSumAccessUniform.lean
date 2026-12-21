module

public import MandelbrotArea.RadialSumAccessTimes
import Ray.Analytic.Log
import Ray.Multibrot.Basic
import Ray.Manifold.Analytic
import Ray.Manifold.Manifold
import Ray.Dynamics.Postcritical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform approach along a full interval of real times
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section

namespace Access
open Julia Expansion Separation
open scoped Classical

variable {a b c p x y z w v u : ℂ} {i j k l m n N L h : ℕ}
  {r R t s d ε M₀ : ℝ} {S U V : Set ℂ}
  {f g F G : ℂ → ℂ} {Y : ℕ → ℂ → ℂ}

public lemma any_time (s : c ∈ M) (q : 0 < n) (r : ‖w‖ = 1) (P : p ∈ body c)
    (b : 0 < x.re) (a : Tendsto (fun i ↦ sample c w n i x) atTop (𝓝 p))
    (l : 0 < y.re) : Tendsto (fun i ↦ sample c w n i y) atTop (𝓝 p) := by
  apply spread (Z:=sample c w n) (f:=fun _ ↦ p) (convex_halfSpace_re_gt 0).isPreconnected
    _ b l a
  intro v j
  obtain ⟨R,o,k⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds j)
  obtain ⟨A,h⟩ := sample_bound s q r P (fun _ m ↦ k m)
  exact ⟨R,A,o,Eventually.of_forall h⟩

public lemma uniform_times (s : c ∈ M) (q : 0 < n) (r : ‖w‖ = 1) (P : p ∈ body c)
    (b : 0 < x.re) (a : Tendsto (fun i ↦ sample c w n i x) atTop (𝓝 p))
    (u : 1 ≤ R) (e : 0 < ε) :
    ∀ᶠ i in atTop, ∀ t ∈ Icc (1:ℝ) R, dist (sample c w n i t) p < ε := by
  have j : 0 < R := zero_lt_one.trans_le u
  have h (z : ℂ) (k : z ∈ ball (R:ℂ) R) : 0 < z.re := by
    rw [mem_ball,dist_eq_norm] at k
    have d := Complex.abs_re_le_norm (z-R)
    rw [Complex.sub_re,Complex.ofReal_re] at d
    linarith [(abs_le.mp d).1]
  obtain ⟨A,o⟩ := sample_bound s q r P h
  have v : 0 ≤ (R-1)/R := div_nonneg (sub_nonneg.mpr u) j.le
  have f : (R-1)/R < 1 := (div_lt_one j).mpr (by linarith)
  have g := uniform_disk (Z:=sample c w n) (f:=fun _ ↦ p) j v f A
    (Eventually.of_forall o) (any_time s q r P b a (by simpa using j : 0 < (R:ℂ).re))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp g ε e] with i m
  intro t y
  rw [dist_comm]
  apply m
  rw [mem_closedBall,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr y.2),
    div_mul_cancel₀ _ j.ne']
  linarith [y.1]

end Access

end
end MandelbrotArea.Periods.Renorm
