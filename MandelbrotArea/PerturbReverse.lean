module

public import MandelbrotArea.PerturbForward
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
# All exact attracting periods inside the scaled set are captured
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

@[expose] public def plain (z : ℂ × ℂ) := z.2+z.1

public lemma plain_small : Small plain where
  ana := fun _ _ _ _ ↦ analyticAt_snd.add analyticAt_fst
  err := by intro s _ y _;simp [plain]

public lemma plain_quadratic : quadratic plain := fun _ ↦ rfl

public lemma confined_phase (u : x ∈ boundedReturns H)
    (v : Inside plain (period H*k) x y)
    (t : Tendsto (fun n ↦ track plain x (period H*k*n)) atTop (𝓝 y)) (i : ℕ) :
    ‖Shape.phase H x ((quad x)^[period H*i] y)‖ ≤ 4 := by
  have d : Tendsto (fun n ↦ (quad x)^[period H*k*n] 0) atTop (𝓝 y) := t
  have p : ContinuousAt ((quad x)^[period H*i]) y := (v.slice _).continuousAt
  have j := (p.tendsto.comp d).const_mul (Shape.scale H x)
  apply le_of_tendsto j.norm
  refine Eventually.of_forall fun n ↦ ?_
  change ‖Shape.phase H x ((quad x)^[period H*i] ((quad x)^[period H*k*n] 0))‖ ≤ 4
  rw [← iterate_add_apply,mul_assoc,← mul_add]
  exact u.2 _

public theorem reverse (m : Step H 128 δ) (h : Small (kernel H)) (k : ℕ) :
    slice H k ⊆ locus (kernel H) k := by
  intro a ha
  have l := norm_parameter ha.1
  have d := regular_scale m l
  let x := lift H a
  have f : x ∈ layer (period H*k) := ha.2
  obtain ⟨z,b⟩ := plain_quadratic.through plain_small f
  obtain ⟨j,w⟩ := b.synchronize
  let y := (act plain x)^[j] z
  have v : Inside plain (period H*k) x y := b.rotate j
  have g : 0 < k := Nat.pos_of_ne_zero (fun e ↦ by have := v.pos;rw [e,mul_zero] at this;omega)
  have p : (quad x)^[period H*k] y = y := v.fixed
  have s : (act (kernel H) a)^[k] (Shape.phase H x y) = Shape.phase H x y := by
    rw [cycle_scale d];exact congrArg _ p
  refine ⟨Shape.phase H x y,⟨h,l.trans (by norm_num),fun i ↦ ?_⟩,g,least g s ?_,?_⟩
  · rw [cycle_scale d]
    exact (confined_phase ha.1 v w i).trans (by norm_num)
  · intro i hi e
    rw [cycle_scale d] at e
    have q : period H*i ∈ Ioo 0 (period H*k) :=
      ⟨Nat.mul_pos (period_pos H) hi.1,Nat.mul_lt_mul_of_pos_left hi.2 (period_pos H)⟩
    exact v.early _ q (mul_left_cancel₀ d e)
  rw [cycle_weight d,← plain_quadratic.mult_eq]
  exact v.attracting

public theorem exact_slice (m : Step H 128 δ) (h : Small (kernel H)) (k : ℕ) :
    locus (kernel H) k = slice H k :=
  Subset.antisymm (forward m k) (reverse m h k)

end
end MandelbrotArea.Periods.Perturbation
