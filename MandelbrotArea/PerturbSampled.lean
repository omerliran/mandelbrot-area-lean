module

public import MandelbrotArea.PerturbOrbitGraph
public import MandelbrotArea.PerturbTransform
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
# The actual sampled critical orbit in a parameter window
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

open Atlas

public lemma unit_scale (h : x ∈ closure attracting) :
    Shape.scale H (A.transform x) ≠ 0 :=
  A.inner.regular _ (A.transforms h).1

public lemma transported (h : x ∈ closure attracting) (i : ℕ) :
    A.post x i e = Shape.sample H i (A.transform x) := by
  rw [Atlas.post,A.finish]
  exact scaled_track (A.unit_scale h) i

public lemma post_val (h : x ∈ closure attracting) (i : ℕ) :
    A.post x i e = Shape.scale H (A.transform x) *
      (quad (A.transform x))^[period H*i] 0 := A.transported h i

public lemma sampled_iff (h : x ∈ closure attracting) (i j : ℕ) :
    (quad (A.transform x))^[period H*i] 0 = (quad (A.transform x))^[period H*j] 0 ↔
      (quad x)^[i] 0 = (quad x)^[j] 0 := by
  rw [← A.post_eq_iff A.radius h,A.post_val h,A.post_val h,
    mul_right_inj' (A.unit_scale h)]

public lemma missed (h : x ∈ closure attracting) (i : ℕ) (v : ¬period H ∣ i) :
    128 < ‖Shape.scale H (A.transform x) * (quad (A.transform x))^[i] 0‖ := by
  have d := A.transforms h
  have w : i % period H ≠ 0 := fun z ↦ v (Nat.dvd_of_mod_eq_zero z)
  have u := A.control.choose_spec.avoid _
    (d.1.trans (by norm_num : (4:ℝ) ≤ 128)) _
    ((d.2 (i / period H)).trans (by norm_num : (4:ℝ) ≤ 128)) _
    (Nat.pos_of_ne_zero w) (Nat.mod_lt i (period_pos H))
  rw [← iterate_add_apply,Nat.mod_add_div] at u
  exact u

@[expose] public def returns (H : ↑components) (y : ℂ) :=
  closure (range fun i : ℕ ↦ (quad y)^[period H*i] 0)

public lemma orbit_range (h : x ∈ closure attracting) :
    (Homeomorph.mulLeft₀ _ (A.unit_scale h)) '' returns H (A.transform x) = A.orbitSet x e := by
  rw [returns,Homeomorph.image_closure,← range_comp,orbitSet]
  congr 2
  exact funext (fun i ↦ (A.post_val h i).symm)

@[expose] public def scaleOrbit (h : x ∈ closure attracting) :
    returns H (A.transform x) ≃ₜ A.orbitSet x e :=
  ((Homeomorph.mulLeft₀ _ (A.unit_scale h)).image _).trans (Homeomorph.setCongr (A.orbit_range h))

public def orbitCopy (h : x ∈ closure attracting) :
    orbitClosure x ≃ₜ returns H (A.transform x) :=
  (A.orbitMotion A.radius h).trans (A.scaleOrbit h).symm

public lemma copy_spec (h : x ∈ closure attracting) (z : orbitClosure x) :
    (z.val,Shape.scale H (A.transform x)*(A.orbitCopy h z).val) ∈ A.orbitGraph x e := by
  have v : A.scaleOrbit h (A.orbitCopy h z) = A.orbitMotion A.radius h z :=
    (A.scaleOrbit h).apply_symm_apply _
  have m : (z.val,(A.scaleOrbit h (A.orbitCopy h z)).val) ∈ A.orbitGraph x e := by
    rw [v]
    exact A.orbit_spec A.radius h z
  exact m

end Model

end
end MandelbrotArea.Periods.Perturbation
