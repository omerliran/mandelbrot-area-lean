module

public import MandelbrotArea.SurgeryRootFloorMoment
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
# A single weighted distance test in the dynamical plane
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Surgery.RootFloor
noncomputable section

open Renorm Renorm.Visits Renorm.Visits.Punctures Renorm.Visits.Punctures.Contacts
open LastDisk

variable {c x y z a w : ℂ} {n i j k m : ℕ} {r R B L A C d D δ : ℝ}

open QuadTransfer.Bands QuadTransfer.Bands.Test QuadTransfer.Bands.Test.Prefix
open Rescaling.Span

variable {N : ℕ} {I : Finset ℕ} {t ξ α K : ℝ}


public lemma RootBound.deep (h : RootBound A c n B ξ) (a : scaleCost ≤ A)
    (s : c ∉ attracting) (l : 1 ≤ L) (e : B*Real.exp (ξ*Real.log L) < 1) :
    Contacts.Deep c n L := by
  intro i t
  by_contra! k
  obtain ⟨z,⟨j,u,Z⟩,Y⟩ := first_root s i
  have E := h j (u.trans_lt t) (Real.log L) (Real.log_nonneg l) z Z
    (by rw [Real.exp_log (one_pos.trans_le l)]
        exact Y.trans (mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) k.le 2)
          (sq_nonneg _) ((zero_le_one.trans scale_one).trans a)))
  exact ((weights_mono c (u.trans t.le)).trans E).not_gt
    (mul_lt_of_lt_one_left (weights_pos c j) e)

public lemma RootBound.weaken (h : RootBound A c n B ξ) (t : B ≤ C) :
    RootBound A c n C ξ := fun i l x v z Z Y ↦
  (h i l x v z Z Y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le) (weights_pos c i).le)

/-- A fixed comparison with the weighted distances to all earlier
precritical points. The power is allowed to be arbitrarily large. -/
@[expose] public def Below (c : ℂ) (n N : ℕ) (δ : ℝ) :=
  ∀ i < n, ∀ z, (quad c)^[i] z = 0 →
    weights c n*(‖critical n c‖^2)^N ≤ δ*weights c i*(dist z c)^N

public lemma Below.root (h : Below c n N δ) (s : c ∉ attracting)
    (u : 0 < δ) :
    RootBound A c n (δ*A^N) (2*(N:ℝ)) := by
  intro i l t _ z Z D
  have P := norm_pos_iff.mpr (LocalSize.no_zero s n)
  apply le_of_mul_le_mul_right _ (show 0 < (‖critical n c‖^2)^N by positivity)
  have T := weights_pos c i
  refine (h _ l _ Z).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg D N) (mul_pos u T).le).trans_eq ?_)
  rw [mul_pow,mul_pow,mul_pow,← pow_mul,show 2*(N:ℝ)*t=(N:ℝ)*(2*t) by ring,
    Real.exp_nat_mul,two_mul t,Real.exp_add]
  ring

end
end MandelbrotArea.Periods.Surgery.RootFloor
