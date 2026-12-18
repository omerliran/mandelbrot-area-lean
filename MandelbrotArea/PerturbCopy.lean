module

public import MandelbrotArea.PerturbIdentify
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
# A bijection onto entire components passing the return test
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

open Renorm.Visits.Punctures
open Shape
variable {H : ↑components} {L : ℝ}

namespace Model
variable (A : Model H T e)

public lemma index (U : ↑components) :
    ∃ V : ↑components, (central V).val ∈ boundedReturns H ∧
      period V = period H * period U ∧
        EqOn ((A.label U).g e) (project H ∘ Dirichlet.g V) (ball 0 1) := by
  have z : ‖(0:ℂ)‖ < 1 := by norm_num
  obtain ⟨x,m,t⟩ := A.mark U z
  obtain ⟨V,p,v⟩ := NeutralCycle.exact_component m (by rw [t];exact z)
  have l := (A.label U).inside A.radius z
  rw [A.finish] at l
  have q := forward A.control.choose_spec (period U) ⟨_,l⟩
  exact ⟨V,whole_component A.inner v q.1 (Dirichlet.center_in V),p,A.identify p z v⟩

public def copy (U : ↑components) := (A.index U).choose

public lemma center_mem (U : ↑components) : (central (A.copy U)).val ∈ boundedReturns H :=
  (A.index U).choose_spec.1

public lemma exact (U : ↑components) : period (A.copy U) = period H * period U :=
  (A.index U).choose_spec.2.1

public lemma chart (U : ↑components) :
    EqOn ((A.label U).g e) (project H ∘ Dirichlet.g (A.copy U)) (ball 0 1) :=
  (A.index U).choose_spec.2.2

public lemma region (U : ↑components) : A.part e U = project H '' (A.copy U).val :=
  A.region_eq (A.chart U)

public lemma inj : Injective A.copy := by
  intro U V h
  by_contra j
  have d : Disjoint (A.part e U) (A.part e V) := A.disjoint A.radius j
  rw [A.region,A.region,h] at d
  have b := mem_image_of_mem (project H) (Dirichlet.center_in (A.copy V))
  exact disjoint_left.mp d b b

public lemma onto (v : (central V).val ∈ boundedReturns H) : ∃ U, A.copy U = V := by
  have h := Dirichlet.center_in V
  obtain ⟨k,d⟩ := divisible A.inner h v
  have u := (slice_component_iff A.inner h).mpr ⟨v,d⟩
  rw [← A.locus_eq,A.partition A.radius] at u
  obtain ⟨U,l⟩ := mem_iUnion.mp u
  rw [A.region] at l
  obtain ⟨x,hx,b⟩ := l
  have y := project_inj H b
  subst x
  exact ⟨U.val,Subtype.ext (Classical.byContradiction fun m ↦
    disjoint_left.mp (components_disjoint (A.copy U.val).property V.property m) hx h)⟩

public def copies : ↑components ≃ {V : ↑components // (central V).val ∈ boundedReturns H} :=
  Equiv.ofBijective (fun U ↦ ⟨A.copy U,A.center_mem U⟩)
    ⟨fun _ _ h ↦ A.inj (congrArg Subtype.val h),fun V ↦ by
      obtain ⟨U,u⟩ := A.onto V.property
      exact ⟨U,Subtype.ext u⟩⟩

end Model

end
end MandelbrotArea.Periods.Perturbation
