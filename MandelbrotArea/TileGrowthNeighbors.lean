module

public import MandelbrotArea.TileGrowthMean
public import MandelbrotArea.ReturnDivisibility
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
# Control of neighboring diameters and their projection to a shorter cycle
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
noncomputable section

open Expansion Tip Julia Visits

variable {c x y z w : ℂ} {n i j k m q N : ℕ} {U V S : Set ℂ}
  {r R b B t T L ε δ η : ℝ}

variable {P Q : Set ℂ}

public lemma projection (h : Level c q U V) (g : Level c n P Q) (d : q ∣ n) (i : ℕ) :
    width c n P i ≤ width c q U (i%q) := by
  apply diam_mono _ (tile_compact h _).isBounded
  rintro _ ⟨x,H,rfl⟩
  have y : (quad c)^[i] x ∈ tile c q U (i%q) :=
    tile_mod (i:=i) ⟨_,levels_nested h g d H,rfl⟩
  rw [iterate_succ_apply']
  exact follows _ y

public lemma within (h : Level c q U V) (a : x ∈ tile c q U i) : ‖x‖ ≤ 2 := by
  have b : ∀ n, ‖point c x n‖ ≤ 2 :=
    (tile_test h (Nat.mod_lt _ h.pos).le).sub (tile_mod a)
  exact b 0

public theorem successive (h : Level c q U V) (i : ℕ) :
    width c q U i ^ 2 ≤ 4*width c q U (i+1) ∧
      width c q U (i+1) ≤ 4*width c q U i := by
  refine ⟨span_bound (tile_compact h _) (tile_conn h _) (follows _) (tile_compact h _).isBounded,?_⟩
  apply diam_le_of_forall_dist_le (mul_nonneg (by norm_num) diam_nonneg)
  rintro _ ⟨x,X,rfl⟩ _ ⟨y,Y,rfl⟩
  have Z : (quad c)^[i+1] x ∈ tile c q U (i+1) := ⟨_,X,rfl⟩
  have W : (quad c)^[i+1] y ∈ tile c q U (i+1) := ⟨_,Y,rfl⟩
  rw [iterate_succ_apply',iterate_succ_apply' _ _ y,chord,mul_comm]
  exact mul_le_mul ((norm_add_le _ _).trans (by linarith only [within h Z,within h W]))
    (dist_le_diam_of_mem (tile_compact h _).isBounded Z W) dist_nonneg (by norm_num)

end
end MandelbrotArea.Periods.Renorm.Envelope.DiameterGrowth
