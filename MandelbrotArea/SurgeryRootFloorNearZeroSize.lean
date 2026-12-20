module

public import MandelbrotArea.SurgeryRootFloorConnectedGrowth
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
# Bounding inverse derivatives near zero by the initial return time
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

public lemma marked_omits (F : Expansion.Pullback c y n R f)
    (e : R ≤ ‖y‖) (b : j ≤ n) (w : (quad c)^[j] x = 0) :
    x ∉ f '' Renorm.disk := by
  rintro ⟨z,p,rfl⟩
  rcases b.eq_or_lt with v|v
  · subst j
    have u := (coord_at F p).1
    rw [w,mem_ball,dist_zero_left] at u
    exact e.not_gt u
  have g := Backward.through F (Nat.sub_le n j)
  apply Backward.omit_origin g (Nat.sub_pos_of_lt v)
  exact ⟨z,p,by rw [comp_apply,Nat.sub_sub_self b,w]⟩

/-- A derivative floor at a small critical value, using the initial
exclusion as the unit of time. -/
public lemma small_rate (s : c ∉ attracting) (H : ∀ i < t, 4*r ≤ ‖critical i c‖)
    (a : n+1 ≤ b*t) (d : 4*‖critical n c‖ ≤ r) :
    1 ≤ 256*(b:ℝ)^OrbitPower.exponent*‖dyn c (n+1)‖ := by
  by_contra! y
  have b₀ : 0 < b := Nat.pos_of_mul_pos_right ((Nat.succ_pos _).trans_le a)
  obtain ⟨i,j,w⟩ := OrbitPower.earlier_fraction (no_short_of_out s _) b₀ y
  have l : i < t := by
    by_contra! u
    exact j.not_ge (a.trans (Nat.mul_le_mul_left _ (u.trans (Nat.le_succ _))))
  linarith only [w,H i l,d]

public lemma near_zero_size (s : c ∉ attracting) (p : 0 < r)
    (H : ∀ i < t, 4*r ≤ ‖critical i c‖) (a : n+1 ≤ b*t) (d : 4*‖critical n c‖ ≤ r)
    (F : Expansion.Pullback c y n R f) (u : R ≤ r)
    (k : ‖z‖ ≤ 1/2) (m : f z = c) :
    ‖deriv f 0‖ ≤ 4096*(b:ℝ)^OrbitPower.exponent*r^2 := by
  have B := F.slope (mem_ball_zero_iff.mpr (by linarith only [k]) : z ∈ Renorm.disk)
  rw [m] at B
  change ‖dyn c n‖*‖deriv f z‖ = R at B
  have J := small_rate s H a d
  rw [critical_step] at J
  have P : 0 ≤ (b:ℝ)^OrbitPower.exponent := by positivity
  have u₀ := (Univalent.reverse_growth F.ana F.inj (by linarith only [k] : ‖z‖ < 1)).2
  have v : ‖deriv f 0‖ ≤ 16*‖deriv f z‖ := by
    linarith only [u₀,mul_le_mul_of_nonneg_right k (norm_nonneg (deriv f 0))]
  have T := mul_le_mul_of_nonneg_right J (norm_nonneg (deriv f z))
  have Y := mul_le_mul d (B.le.trans u) (by positivity) p.le
  have Z := mul_le_mul_of_nonneg_left Y P
  linarith only [Z,v,T,mul_nonneg P (sq_nonneg r)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
