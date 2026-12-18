module

public import MandelbrotArea.UnitIntegral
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
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Regularity of the summation kernel on the integration paths
-/

open Function Filter Set Metric
open scoped Topology Real

namespace MandelbrotArea.AnalyticSum
noncomputable section


open Complex (I)
variable {f g : ℂ → ℂ} {x t a b r s u v : ℝ} {w z : ℂ} {n m k l p q D : ℕ}

public lemma coord_analytic (k : ℕ) (p : 0 < z.re) : AnalyticAt ℂ (coord k) z := by
  have e : DifferentiableOn ℂ (coord k) {w | 0 < w.re} :=
    fun _ h ↦ (dcoord h _).differentiableAt.differentiableWithinAt
  exact e.analyticAt (Complex.continuous_re.continuousAt (lt_mem_nhds p))

public lemma Bound.analytic (d : Bound f) (b : 2 ≤ r) (t : |x| ≤ r)
    (h : dist z (x:ℂ)*r^d.k < 1) : AnalyticAt ℂ f z := by
  have p : DifferentiableOn ℂ f {w | dist w (x:ℂ) * r^d.k < 1} := by
    intro w v
    exact (d.test b t v).1.differentiableWithinAt
  exact p.analyticAt (((continuous_id'.dist continuous_const).mul
    continuous_const).continuousAt (gt_mem_nhds h))

public lemma trig_analytic (k : ℕ) (h : 0 < z.re) :
    AnalyticAt ℂ (wave k) z ∧
      AnalyticAt ℂ (fun z ↦ (π:ℂ) * Complex.cos (π*coord k z)) z := by
  have p : {w : ℂ | 0 < w.re} ∈ 𝓝 z := Complex.continuous_re.continuousAt (lt_mem_nhds h)
  constructor
  · exact DifferentiableOn.analyticAt (fun _ m ↦
      (dwave m k).differentiableAt.differentiableWithinAt) p
  apply DifferentiableOn.analyticAt _ p
  intro w m
  exact ((((dcoord m k).const_mul (π:ℂ)).ccos).differentiableAt.const_mul _).differentiableWithinAt

variable {F G H : ℝ → ℝ}

namespace Extension
variable (d : Extension F)

public lemma kernel_analytic (m : Cell d.scale.k n z) (h : z ≠ (pole d.scale.k n:ℂ)) :
    AnalyticAt ℂ d.kernel z := by
  have a := d.scale.analytic (le_add_of_nonneg_left (Nat.cast_nonneg _)) m.anchor m.reach
  have b := a.comp (coord_analytic d.scale.k m.pos)
  obtain ⟨v,u⟩ := trig_analytic d.scale.k m.pos
  exact (u.mul (b.sub (v.pow 2)).cexp).div v (m.no_zero h)

public lemma road_analytic (e : |s| = 1) (p : t ∈ Ico (0:ℝ) 1) :
    AnalyticAt ℂ d.kernel (pt (road d.start t) s) := by
  have a : cut d.scale.k 0 ≤ road d.start t := le_add_of_nonneg_right
    (div_nonneg p.1 (sub_pos.mpr p.2).le)
  obtain ⟨n,m⟩ := covered a
  obtain ⟨q,v⟩ := high_edge e m
  exact d.kernel_analytic q (separated v)

public lemma wall_analytic (p : t ∈ Ico (0:ℝ) 1) :
    AnalyticAt ℂ d.kernel (pt d.start (wall t)) := by
  have v : |wall t| ≤ 1 := by
    rw [abs_le,wall]
    constructor <;> linarith [p.1,p.2]
  obtain ⟨q,u⟩ := left_edge d.scale.k 0 v
  exact d.kernel_analytic q (separated u)

end Extension

end
end MandelbrotArea.AnalyticSum
