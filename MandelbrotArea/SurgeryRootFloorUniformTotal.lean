module

public import MandelbrotArea.SurgeryRootFloorMass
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
# A uniform bound on the whole sum of inverse derivatives
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Ramified.Landing.FullPull.Gap.RootRing
open Rescaling
variable {q : ℕ} {K : ℝ}

/-- A uniform bound on the whole inverse-derivative sum. The same
induction treats a disk free of roots and a gap around an annulus.
In the gap case, the near root may be much closer than the input. -/
public theorem uniform_total :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {c x : ℂ} {n : ℕ} {r : ℝ},
      c ∉ attracting → Clear c n r → dist x c ≤ r^2 →
      total c x n ≤ A*weights c n := by
  obtain ⟨C,u,E⟩ := extraction
  let K := max (128*C) LastDisk.width
  have p : 128*C ≤ K := le_max_left _ _
  have d : LastDisk.width ≤ K := le_max_right _ _
  have gl : 4 ≤ K := by linarith only [p,u]
  have kl : 1 ≤ K := by linarith only [gl]
  have kp := one_pos.trans_le kl
  let M := C * (128*K)
  have m : 128*K ≤ M := le_mul_of_one_le_left (by positivity) u
  have v : M ≤ K^2 := by
    unfold M
    linarith only [mul_le_mul_of_nonneg_right p kp.le]
  have t : 1 ≤ M := by linarith only [kl,m]
  obtain ⟨A,a,G⟩ := first_large t
  have ap : 0 < A := by linarith only [a]
  refine ⟨2*A,by linarith only [a],?_⟩
  intro c x n r s
  have H (b : ℕ) :
      (∀ {y : ℂ} {R : ℝ}, Clear c b R → dist y c ≤ R^2 →
        total c y b ≤ 2*A*weights c b) ∧
      (∀ {y : ℂ}, GapAt c b M (dist y c) →
        total c y b ≤ 2*A*weights c b) := by
    induction b using Nat.strong_induction_on with
    | h b ih =>
      have P {y : ℂ} {R : ℝ} (h : Clear c b R) (U : dist y c ≤ R^2) :
          total c y b ≤ 2*A*weights c b := by
        rcases G s h U with Q|⟨j,k,e,V,J,L⟩
        · exact (Q.limit s ap).trans (mul_le_mul_of_nonneg_right
            (by linarith only [a]) (weights_pos _ _).le)
        exact combine s e a V J ((ih k (by omega)).2 L)
      refine ⟨fun h w ↦ P h w,?_⟩
      intro y U
      rcases eq_or_ne y c with rfl|D
      · apply Controlled.limit _ s (by positivity)
        intro i _
        rw [(state y y i).2.deriv]
        exact le_mul_of_one_le_left (norm_nonneg (dyn y i)) (by linarith only [a])
      have q := dist_pos.mpr D
      rcases E (show 32 ≤ 128*K by linarith only [kl]) q U with W|⟨j,l,F⟩
      · let R := Real.sqrt (dist y c)
        have T : R^2 = dist y c := Real.sq_sqrt q.le
        apply P (R:=R) _ T.ge
        refine ⟨Real.sqrt_pos.mpr q,?_⟩
        intro i I z Z
        rw [T]
        exact (mul_le_mul_of_nonneg_right (show LastDisk.width ≤ M by
          linarith only [d,m,kp]) q.le).trans_lt (W i I z Z)
      obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ b from l)
      have N : NoShort c b := fun _ _ g ↦ s (mem_iUnion.mpr ⟨_,g⟩)
      have S := branch_gap F N rfl kl e.symm (U.weaken q m)
      have D₀ : 0 < dist ((quad c)^[j+1] y) c := by
        rw [LastDisk.offset]
        have X := F.outside (x:=y) rfl
        have Y := norm_pos_iff.mpr (N.weaken l.le).nonzero
        exact sq_pos_of_pos (by linarith only [X,mul_pos q Y])
      refine combine s e.symm a ?_ (branch_factor F N rfl gl)
        ((ih k (by omega)).2 (S.weaken D₀ v))
      intro i I
      exact (branch_prefix F rfl I).trans (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  exact (H n).1

end
end MandelbrotArea.Periods.Surgery.RootFloor
