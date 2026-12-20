module

public import MandelbrotArea.SurgeryRootFloorTerminalSelect
public import MandelbrotArea.RimReturnGapVisitOrder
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
# The size of an inverse disk through the critical value
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open Rescaling Rescaling.Span Punctures.Preimages
open QuadTransfer.Bands.Test
variable {K T E : ℝ}

open Ramified.Landing.FullPull.Gap
open ContactsAtScale
variable {H μ σ τ ε η : ℝ} {t l : ℕ} {I : Finset ℕ} {f g : ℂ → ℂ}

/-- A centered inverse disk avoiding zero omits every earlier
preimage, including the preimages at its full depth. -/
public lemma inverse_omits (F : Expansion.Pullback c (critical n c) n R f)
    (e : R ≤ ‖critical n c‖) (b : j ≤ n) (w : (quad c)^[j] x = 0) :
    x ∉ f '' Renorm.disk := by
  rintro ⟨z,p,rfl⟩
  rcases b.eq_or_lt with y|y
  · subst j
    have u := (coord_at F p).1
    rw [w,mem_ball,dist_zero_left] at u
    exact e.not_gt u
  have v := Backward.through F (Nat.sub_le n j)
  apply Backward.omit_origin v (Nat.sub_pos_of_lt y)
  exact ⟨z,p,by rw [comp_apply,Nat.sub_sub_self b,w]⟩

public lemma inverse_quarter (F : Expansion.Pullback c (critical n c) n R f) (a : f 0 = c)
    (e : R ≤ ‖critical n c‖) (b : j ≤ n) (w : (quad c)^[j] x = 0) :
    ‖deriv f 0‖ ≤ 4*dist x c := by
  have r := (show Univalent.Sheet f from ⟨F.ana,F.inj⟩).quarter (inverse_omits F e b w)
  rwa [a,dist_comm] at r

public lemma inverse_size (s : c ∉ attracting)
    (F : Expansion.Pullback c (critical n c) n R f) (a : f 0 = c)
    (e : R ≤ ‖critical n c‖) :
    ‖deriv f 0‖ ≤ 4*scaleCost*‖critical n c‖^2 := by
  obtain ⟨y,⟨i,t,z⟩,k⟩ := first_root s n
  linarith only [inverse_quarter F a e t z,k]

public lemma half_growth (F : Expansion.Pullback c x n R f) (b : ‖z‖ ≤ 1/2) :
    dist (f z) (f 0) ≤ 4*‖deriv f 0‖*‖z‖ := by
  have l : ‖z‖ < 1 := by linarith only [b]
  rw [dist_eq_norm]
  apply (Univalent.growth F.ana F.inj l).trans
  rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.mpr l))]
  have u := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num)
    (by linarith only [b] : 1/2 ≤ 1-‖z‖) 2
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ ‖deriv f 0‖*‖z‖ by positivity)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
