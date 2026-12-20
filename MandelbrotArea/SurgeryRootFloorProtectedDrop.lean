module

public import MandelbrotArea.SurgeryRootFloorReflectedExit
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
# A protected hit gives an arbitrarily deep bounded return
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

public lemma protected_exit (s : c ∉ attracting) (p : 0 < r)
    (u : 0 < δ) (h : Hit c l k d g z)
    (Y : Backward.Inverse c (critical k c) c k (δ*r))
    (e : δ*r ≤ ‖critical k c‖) (q : ‖critical k c‖ ≤ 2*r)
    (b : d ≤ δ*r/2) (x : r*‖dyn c l‖ ≤ K) :
    ‖dyn c (l-k)‖ ≤ 256*scaleCost*K/δ := by
  have o := zero_lt_one.trans_le Span.scale_one
  have y := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) q 2)
    (mul_pos o (Backward.regular (no_short_of_out s l) l le_rfl)).le
  have a := mul_le_mul_of_nonneg_left x (mul_pos o p).le
  rw [le_div_iff₀ u]
  apply le_of_mul_le_mul_left _ p
  linarith only [reflected_exit s h Y e b,y,a]

public lemma protected_drop (s : c ∉ attracting) (p : 0 < r)
    (a : 1 ≤ C) (h : Hit c l k d g z)
    (Y : Backward.Inverse c (critical k c) c k (δ*r))
    (e : δ*r ≤ ‖critical k c‖) (q : ‖critical k c‖ ≤ 2*r)
    (b : 64*scaleCost*C^2*d ≤ δ*r) :
    C*‖critical (l-k-1) c‖ < r := by
  have o := zero_lt_one.trans_le Span.scale_one
  have x := zero_lt_one.trans_le a
  let η := 1/(64*scaleCost*C^2)
  have u : 0 < η := by unfold η; positivity
  have D : d ≤ η*(δ*r) := by
    unfold η
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀' (by positivity)]
    exact b
  have v : η ≤ 1/2 := by
    unfold η
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [one_le_mul_of_one_le_of_one_le Span.scale_one (one_le_pow₀ a (n:=2))]
  have V := reflected_small s h Y e D v
  apply lt_of_pow_lt_pow_left₀ 2 p.le
  rw [mul_pow]
  have Q := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) q 2)
    (mul_pos o u).le
  have L : ‖critical (l-k-1) c‖^2 < 64*scaleCost*r^2*η := by linarith only [V,Q]
  unfold η at L
  field_simp at L
  linarith only [L]

end
end MandelbrotArea.Periods.Surgery.RootFloor
