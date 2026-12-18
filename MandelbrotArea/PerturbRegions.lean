module

public import MandelbrotArea.PerturbLabels
import Ray.Koebe.Koebe
import Ray.Koebe.DiskArea
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Ray.Analytic.Analytic
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Partition of the attracting parameters of each exact period
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Perturbation
noncomputable section

variable {F G : ℂ × ℂ → ℂ} {f g : ℂ → ℂ}
  {a b c s t u v w x y z : ℂ} {r R ε δ K : ℝ} {i j k m n : ℕ}

variable {T : ℂ → ℂ × ℂ → ℂ} {e : ℂ} {p q : ℂ × ℂ × ℂ}

open MeasureTheory
variable {U V : ↑components}

@[expose] public def locus (F : ℂ × ℂ → ℂ) (k : ℕ) := {a | ∃ x, Inside F k a x}

public lemma quadratic.locus_eq (h : quadratic F) (s : Small F) (k : ℕ) :
    locus F k = layer k := by
  ext a
  exact ⟨fun ⟨_,v⟩ ↦ NeutralCycle.exact_layer (h.mark v).1 (h.mark v).2,h.through s⟩

public lemma Sheet.open_region (b : Sheet T k) (l : ‖e‖ < 1) : IsOpen (b.region e) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  have p := norm_pos_iff.mpr ((b.inj l).deriv_ne_zero isOpen_ball hz (b.slice l z hz))
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hz)
  exact mem_of_superset (ball_mem_nhds _ (by positivity : 0 < r*‖deriv (b.g e) z‖/4))
    ((koebe_quarter' ((b.slice l).mono sub) ((b.inj l).mono sub)).trans (image_mono sub))

namespace Atlas
variable (H : Atlas T)

@[expose] public def part (e : ℂ) (U : ↑components) := (H.label U).region e

public lemma bound (l : ‖e‖ < 1) (U : ↑components) :
    H.part e U ⊆ closedBall 0 4 := by
  rintro _ ⟨w,hw,rfl⟩
  exact mem_closedBall_zero_iff.mpr
    ((H.label U).inside l (mem_ball_zero_iff.mp hw)).capture.1.interior.le

public lemma disjoint (l : ‖e‖ < 1) : Pairwise (Function.onFun Disjoint (H.part e)) := by
  intro U V h
  apply disjoint_left.mpr
  intro x hx hy
  have eq := ((H.label U).overlap H.deformation (H.label V) l hx hy).2 0 (by norm_num)
  rw [H.source,H.source] at eq
  exact h (Subtype.ext eq)

public lemma partition (l : ‖e‖ < 1) (k : ℕ) :
    locus (T e) k = ⋃ U : {U : ↑components // period U = k}, H.part e U.val := by
  ext a
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨b,m,_⟩ := H.deformation.sheet l h
    have z : ‖(0:ℂ)‖ < 1 := by norm_num
    have u := H.initial.mark (b.inside z z)
    obtain ⟨U,y,v⟩ := NeutralCycle.exact_component u.1 u.2
    have j : b.g 0 0 ∈ (H.label U).region 0 := by rw [H.source];exact v
    have p := (b.overlap H.deformation (H.label U) z ⟨0,origin,rfl⟩ j).2 e l
    exact mem_iUnion.mpr ⟨⟨U,y⟩,by change a ∈ (H.label U).region e;rw [← p];exact (show a ∈ b.region e from
      ⟨_,mem_ball_zero_iff.mpr h.attracting,m⟩)⟩
  · intro v
    obtain ⟨⟨U,rfl⟩,w,hw,rfl⟩ := mem_iUnion.mp v
    exact ⟨_,(H.label U).inside l (mem_ball_zero_iff.mp hw)⟩

end Atlas

end
end MandelbrotArea.Periods.Perturbation
