module

public import MandelbrotArea.SurgeryRootFloorSignedChange
public import MandelbrotArea.SurgeryRootFloorFinalLinear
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
# The complex speed of a moving preimage
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open ReturnJet.Reciprocal.Translation
variable {ε η T S K : ℝ} {f g F : ℂ → ℂ}


/-- The derivative of the displacement between a parameter and a
moving preimage uses the inverse derivatives at that preimage. -/
public theorem moving_sum (p : Schottky.Pull c R n f) (s : Schottky.clear c R n)
    (v : a ∈ ball c R) :
    deriv (id-f) a = ∑ i ∈ Finset.range (n+1), (deriv ((quad a)^[i]) (f a))⁻¹ := by
  induction n generalizing f with
  | zero =>
    have H : id - f =ᶠ[𝓝 a] (id : ℂ → ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds v] with b V
      have P : f b = 0 := p.ends _ V
      simp [P]
    rw [H.deriv_eq,Finset.sum_range_one,(state a (f a) 0).2.deriv,deriv_id']
    exact inv_one.symm
  | succ n ih =>
    have q := p.nonzero s (Nat.lt_succ_self n) a v
    have L := ih p.forward (fun b t i l ↦ s b t i (Nat.lt_succ_of_lt l))
    have d := (p.ana a v).differentiableAt
    have e : (id-(fun b ↦ quad b (f b))) = -(fun b ↦ (f b)^2) := by
      ext b
      simp only [Pi.sub_apply,id_eq,quad,Pi.neg_apply]
      ring
    rw [e,(d.hasDerivAt.fun_pow 2).neg.deriv] at L
    norm_num at L
    rw [deriv_sub differentiableAt_id d,deriv_id',Finset.sum_range_succ',
      (state a (f a) 0).2.deriv]
    have P (i : ℕ) : (deriv ((quad a)^[i+1]) (f a))⁻¹ =
        (deriv ((quad a)^[i]) (quad a (f a)))⁻¹ * (2*f a)⁻¹ := by
      rw [iterate_succ,deriv_comp _ (state a _ i).2.differentiableAt
        (quad_deriv _ _).differentiableAt,(quad_deriv _ _).deriv,mul_inv]
    simp_rw [P]
    rw [← Finset.sum_mul,← L]
    change 1-deriv f a = _ + (1:ℂ)⁻¹
    field_simp
    ring

end
end MandelbrotArea.Periods.Surgery.RootFloor
