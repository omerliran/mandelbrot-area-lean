module

public import MandelbrotArea.OrbitReflection
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A real branch above the diagonal can only meet it to the right
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts Schottky
open scoped ComplexConjugate
variable {R r b y : ℝ} {n j m : ℕ} {g : ℂ → ℂ} {u : ℂ}

public theorem real_direction (p : 0 < R) (h : Pull t R n g) (d : conj (g t) = g t)
    (k : t < (g t).re) (l : (b:ℂ) ∈ ball (t:ℂ) R) (e : g b = b) : t < b := by
  by_contra! v
  let f (x : ℝ) := x - (g x).re
  have j (x : ℝ) (a : x ∈ Icc b t) : (x:ℂ) ∈ ball (t:ℂ) R := by
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr v)] at l
    rw [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr a.2)]
    linarith only [l,a.1]
  have fd (x : ℝ) (a : x ∈ Icc b t) : HasDerivAt f (1-(deriv g x).re) x :=
    (hasDerivAt_id' x).sub (h.ana _ (j _ a)).differentiableAt.hasDerivAt.real_of_complex
  have c : IsCompact (Icc b t ∩ {x | 0 ≤ f x}) := by
    have y : ContinuousOn f (Icc b t) :=
      fun _ a ↦ (fd _ a).continuousAt.continuousWithinAt
    exact isCompact_Icc.of_isClosed_subset (y.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨x,w,m⟩ := c.exists_isMaxOn
    ⟨b,left_mem_Icc.mpr v,show 0 ≤ f b by simp [f,e]⟩ continuousOn_id
  have o : 0 ≤ f x := w.2
  have a : x < t := lt_of_le_of_ne w.1.2 (by
    rintro rfl
    exact k.not_ge (sub_nonneg.mp o))
  have r : ∀ᶠ y in 𝓝[>] x, 0 < f y := by
    rcases o.lt_or_eq with u|u
    · exact (fd x w.1).continuousAt.continuousWithinAt.eventually (lt_mem_nhds u)
    have z : g x = x := (real_root p h d (j _ w.1)).symm.trans
      (congrArg Complex.ofReal (sub_eq_zero.mp u.symm).symm)
    have y := (fd x w.1).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
    filter_upwards [y.eventually (lt_mem_nhds (real_crossing h (j _ w.1) z)),self_mem_nhdsWithin]
      with t ht b
    change x < t at b
    rwa [slope_def_field,← u,sub_zero,lt_div_iff₀ (sub_pos.mpr b),zero_mul] at ht
  obtain ⟨y,g',u⟩ := (r.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT a))).exists
  exact u.1.not_ge (m ⟨⟨w.1.1.trans u.1.le,u.2⟩,g'.le⟩)

end
end MandelbrotArea.Rigidity.Segment
