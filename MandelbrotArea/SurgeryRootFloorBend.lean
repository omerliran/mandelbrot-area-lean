module

public import MandelbrotArea.SurgeryRootFloorPolydisk
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Reciprocal derivatives in the dynamical plane
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {b : ℕ → ℝ} {S T : ℝ}

/-- Spatial derivative of the reciprocal derivative of the iterate,
evaluated at the critical value. -/
@[expose] public def bend (c : ℂ) (i : ℕ) :=
  deriv (fun x ↦ (deriv ((quad c)^[i]) x)⁻¹) c

@[expose] public def bendSum (c : ℂ) (i : ℕ) :=
  ∑ j ∈ Finset.range i, bend c j

public lemma bendSum_step (c : ℂ) (i : ℕ) :
    bendSum c (i+1) = bendSum c i + bend c i := Finset.sum_range_succ _ i

public lemma bend_zero (c : ℂ) : bend c 0 = 0 := by
  have I : (fun x ↦ (deriv ((quad c)^[0]) x)⁻¹) = fun _ ↦ (1:ℂ) := by
    funext x
    rw [(state c x 0).2.deriv]
    exact inv_one
  rw [bend,I,deriv_const']

public lemma next_nonzero (s : dyn c (i+1) ≠ 0) : critical i c ≠ 0 := by
  intro d
  rw [dyn_succ,d,mul_zero,zero_mul] at s
  exact s rfl

public lemma bend_step (s : dyn c (i+1) ≠ 0) :
    bend c (i+1) = bend c i/(2*critical i c)-1/(2*critical i c^2) := by
  have q := Return.dyn_before s (Nat.le_succ _)
  have p := next_nonzero s
  let F := (quad c)^[i]
  have H : (fun x ↦ (deriv ((quad c)^[i+1]) x)⁻¹) =
      (fun x ↦ (deriv F x)⁻¹)/(fun x ↦ 2*F x) := by
    funext x
    rw [iterate_succ',deriv_comp _ (quad_deriv _ _).differentiableAt
      (state c x i).2.differentiableAt,(quad_deriv _ _).deriv,Pi.div_apply]
    simp only [F,mul_inv_rev,div_eq_mul_inv]
  have Y : HasDerivAt (fun x ↦ (deriv F x)⁻¹) (bend c i) c :=
    (((iterate_entire c i).deriv c (mem_univ _)).inv (by rwa [(state c c i).2.deriv])).differentiableAt.hasDerivAt
  have V : HasDerivAt (fun x ↦ 2*F x) (2*dyn c i) c :=
    (state c c i).2.const_mul 2
  have Z : 2*F c ≠ 0 := mul_ne_zero (by norm_num) (by rwa [show F c = critical i c from (critical_eq i c).symm])
  rw [bend,H,(Y.div V Z).deriv]
  change ((bend c i * (2*F c) - (deriv F c)⁻¹ * (2*dyn c i))/(2*F c)^2) = _
  rw [show F c = critical i c from (critical_eq i c).symm,show deriv F c = dyn c i from (state c c i).2.deriv]
  field_simp

end
end MandelbrotArea.Periods.Surgery.RootFloor
