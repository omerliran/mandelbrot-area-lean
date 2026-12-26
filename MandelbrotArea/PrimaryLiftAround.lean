module

public import MandelbrotArea.PrimaryLiftLocal
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
# Uniform confinement of all lifts from a fixed neighborhood
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Windows
noncomputable section
open Polynomial
open scoped ComplexConjugate unitInterval

variable {m n i j k l N J d e : ℕ} {D E V U W K H A B S T Y Y' : Set ℂ} {x y z a c : ℂ}
  {L δ r s : ℝ} {ψ φ g f : ℂ → ℂ} {b : Sizes} {G : ℕ → ℂ → ℂ}
  {γ η : C(I,ℂ)} {t u : I}

/-- Fix the base path. Comparing any two times costs a finite factor
independent of the depth, the chosen lift and the omitted point. -/
public theorem Omitted.compare (h : Omitted c K) (q : ∀ t, γ t ∉ K) (u t : I) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {η : C(I,ℂ)}, Over c n η γ → ∀ a ∈ K,
      dist (η t) a ≤ C * dist (η u) a := by
  let P (i j : I) := ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {η : C(I,ℂ)}, Over c n η γ →
    ∀ a ∈ K, dist (η j) a ≤ C * dist (η i) a
  apply PreconnectedSpace.induction₂' P _ _ u t
  · intro i
    obtain ⟨V,b,f⟩ := h.local_dist q i
    filter_upwards [b] with j d
    exact ⟨⟨4,by norm_num,fun s a l => (f j d s a l).1⟩,
      ⟨4,by norm_num,fun s a l => (f j d s a l).2⟩⟩
  constructor
  rintro i j k ⟨C,p,e⟩ ⟨D,r,f⟩
  refine ⟨D*C,mul_pos r p,?_⟩
  intro n η v a b
  rw [mul_assoc]
  exact (f v a b).trans (mul_le_mul_of_nonneg_left (e v a b) r.le)

/-- All lifts starting sufficiently near a fixed omitted point stay
in a given neighborhood of it, uniformly in the iterate. -/
public theorem Omitted.stay (h : Omitted c K) (q : ∀ t, γ t ∉ K) (b : a ∈ K)
    (v : W ∈ 𝓝 a) :
    ∀ᶠ z in 𝓝 a, ∀ t : I, ∀ {n : ℕ} {η : C(I,ℂ)}, Over c n η γ → η 0 = z → η t ∈ W := by
  let P (z : ℂ) (t : I) := ∀ {n : ℕ} {η : C(I,ℂ)}, Over c n η γ → η 0 = z → η t ∈ W
  suffices w : ∀ᶠ z in 𝓝 a, ∀ t ∈ (univ : Set I), P z t by
    exact w.mono fun _ y t => y t (mem_univ _)
  obtain ⟨ρ,pos,inner⟩ := Metric.mem_nhds_iff.mp v
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro t _
  obtain ⟨C,p,step⟩ := h.compare q 0 t
  obtain ⟨V,l,f⟩ := h.local_dist q t
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (ball_mem_nhds a (div_pos pos
    (mul_pos (by norm_num : (0:ℝ) < 4) p))) l] with y g
  intro n η k e
  apply inner
  rw [mem_ball]
  have r := (f _ g.2 k a b).1.trans (mul_le_mul_of_nonneg_left (step k a b) (by norm_num))
  rw [e,← mul_assoc] at r
  exact r.trans_lt ((lt_div_iff₀' (by positivity : 0 < 4*C)).mp (mem_ball.mp g.1))

end
end MandelbrotArea.Periods.Renorm.Coverage.Windows
