module

public import MandelbrotArea.RepellingPreimages
public import MandelbrotArea.InverseChart
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Parameter-dependent inverse branches with separated intermediate iterates

Separation is uniform over a neighborhood in the two input variables.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Landing
noncomputable section


open NeutralCycle
variable {c p z v x w : ℂ} {q m i n : ℕ} {r d R k : ℝ}

variable {G H : ℂ × ℂ → ℂ} {b : ℂ → ℂ} {A : ℝ}

public structure Back (G : ℂ × ℂ → ℂ) (n : ℕ) (d : ℝ) (s z : ℂ) : Prop where
  analytic : AnalyticAt ℂ G (s,z)
  value : point s (G (s,z)) n = z
  gap : ∀ i < n, d < ‖point s (G (s,z)) i‖

public lemma back_gap (a : AnalyticAt ℂ G (c,z)) (e : G (c,z) = x)
    (h : mulAt c x m ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z),
      ∀ i < m, d < ‖point v.1 (G v) i‖ := by
  have t : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ i ∈ Iio m, d < ‖point c x i‖ :=
    (eventually_all_finite (finite_Iio _)).mpr fun i hi ↦
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (norm_pos_iff.mpr (point_nonzero h i hi)))
  obtain ⟨d,l,k⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and t).exists
  refine ⟨d,l,(eventually_all_finite (finite_Iio m)).mpr ?_⟩
  intro i hi
  have o : AnalyticAt ℂ (fun v ↦ move i (v.1,G v)) (c,z) :=
    (an_move i _).comp (analyticAt_fst.prod a)
  exact o.continuousAt.norm.tendsto.eventually_const_lt (show d < ‖move i (c,G (c,z))‖ by
    rw [e]; exact k i hi)

public theorem inverse (e : point c x m = z) (h : mulAt c x m ≠ 0) :
    ∃ (G : ℂ × ℂ → ℂ) (d : ℝ), 0 < d ∧ G (c,z) = x ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (c,z), Back G m d v.1 v.2 := by
  have p := an_move m (c,x)
  obtain ⟨L,a,k,_,o⟩ := invert (p.prod analyticAt_fst) (show (move m (c,x),c) = (z,c) from
    Prod.ext e rfl) (parameter_kernel p (by rwa [dz_move]))
  let G := fun v : ℂ × ℂ ↦ (L (v.2,v.1)).2
  have f : AnalyticAt ℂ Prod.swap (c,z) := analyticAt_snd.prod analyticAt_fst
  have g : AnalyticAt ℂ G (c,z) := analyticAt_snd.comp (a.comp_of_eq f rfl)
  have w : G (c,z) = x := congrArg Prod.snd k
  obtain ⟨d,l,u⟩ := back_gap g w h
  refine ⟨G,d,l,w,?_⟩
  filter_upwards [g.eventually_analyticAt,u,f.continuousAt.eventually o] with v s t j
  change (move m (L (v.2,v.1)),(L (v.2,v.1)).1) = (v.2,v.1) at j
  rw [Prod.mk.injEq] at j
  refine ⟨s,?_,t⟩
  exact (congrArg (fun r ↦ point r (G v) m) j.2.symm).trans j.1

end
end MandelbrotArea.Periods.Renorm.Landing
