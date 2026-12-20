module

public import MandelbrotArea.SurgeryRootFloorFewSlow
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
# Controlling the complementary derivative at a protected hit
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

variable {S : Set ℂ} {b q : ℕ} {h ρ α β : ℝ}

open RigidReturn RigidReturn.Extension
open LocalCubic.Target
variable {U T₀ : Set ℂ} {M : ℝ}

public lemma half_distortion (F : Expansion.Pullback c x n R f)
    (m : ‖w‖ ≤ 1/2) : ‖deriv f w‖ ≤ 16*‖deriv f 0‖ := by
  have l : ‖w‖ < 1 := by linarith only [m]
  have u := (le_div_iff₀ (pow_pos (sub_pos.mpr l) 3)).mp
    (Univalent.derivative_upper F.ana F.inj l)
  have y := pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num)
    (show 1/2 ≤ 1-‖w‖ by linarith only [m]) 3
  have z := mul_le_mul_of_nonneg_right (show 1+‖w‖ ≤ 2 by linarith only [l])
    (norm_nonneg (deriv f 0))
  linarith only [u,z,mul_le_mul_of_nonneg_left y (norm_nonneg (deriv f w))]

/-- The same hit which gives a small complementary visit controls
the exit derivative there. The continuation only concerns order k. -/
public theorem reflected_exit (s : c ∉ attracting)
    (h : Hit c l k d g z) (Y : Backward.Inverse c (critical k c) c k R)
    (e : R ≤ ‖critical k c‖) (b : d ≤ R/2) :
    R*‖dyn c (l-k)‖ ≤ 64*scaleCost*‖critical k c‖^2*‖dyn c l‖ := by
  obtain ⟨f,F,a⟩ := Y
  have B : (quad c)^[k] (g 0) = critical l c := by
    rw [h.chart.solves 0 Charts.center_mem,mul_zero,add_zero]
  have d₀ : dist ((quad c)^[k] (g 0)) (critical k c) < R/2 := by
    rw [B,dist_comm]
    exact h.interior.trans_le b
  have M : (quad c)^[k] (g 0) ∈ ball (critical k c) R :=
    mem_ball.mpr (d₀.trans (half_lt_self F.pos))
  obtain ⟨w,m,W,G⟩ := lens_value h.chart F h.inside Charts.center_mem
    (h.reaches.trans a.symm) Charts.center_mem M
  have y : ‖w‖ ≤ 1/2 :=
    le_of_mul_le_mul_left (by linarith only [G,d₀] : R*‖w‖ ≤ R*(1/2)) F.pos
  have Q := F.slope m
  rw [W,h.base] at Q
  have j := h.prior
  have Z := chain_rule (c:=c) (Nat.sub_le l k)
  rw [Nat.sub_sub_self j.le] at Z
  have V : R*‖dyn c (l-k)‖ = ‖deriv f w‖*‖dyn c l‖ := by
    rw [Z,norm_mul,← mul_assoc,mul_comm ‖deriv f w‖,Q]
  rw [V]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [half_distortion F y,inverse_size s F a e]) (norm_nonneg _)

end
end MandelbrotArea.Periods.Surgery.RootFloor
