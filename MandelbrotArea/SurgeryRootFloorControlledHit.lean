module

public import MandelbrotArea.SurgeryRootFloorSegmentTotal
public import MandelbrotArea.SurgeryRootFloorReflectedSmall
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
# Slope control at the first contact of a failed inverse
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

/-- Contacts can be truncated to any radius strictly larger
than the distance between orbit values. -/
public lemma truncate_hit (h : Hit c l k R g z)
    (u : dist (critical k c) (critical l c) < d) :
    ∃ r ≤ d, ∃ f w, Hit c l k r f w := by
  rcases le_or_gt R d with a|a
  · exact ⟨R,a,g,z,h⟩
  have p := dist_nonneg.trans_lt u
  have b := h.chart.pos
  let β := d/R
  have m : 0 < β := div_pos p b
  have n : β < 1 := (div_lt_one b).mpr a
  have t : (β:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.ne'
  refine ⟨R*β,by unfold β; rw [mul_div_cancel₀ _ b.ne'],Backward.restrict g β,z/(β:ℂ),
    h.prior,Backward.narrow h.chart m n,by simpa [Backward.restrict] using h.base,?_,?_⟩
  · apply mem_ball_zero_iff.mpr
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg m.le,div_lt_one m]
    rw [h.radius] at u
    exact (lt_div_iff₀' b).mpr u
  rw [Backward.restrict,mul_div_cancel₀ _ t,h.reaches]

/-- At the first obstructing radius the full inverse still exists,
so the order of the contact has controlled derivative. -/
public theorem controlled_hit (s : c ∉ attracting) (p : 0 < d)
    (h : ¬ Backward.Inverse c (critical l c) c l d) :
    ∃ k < l, ‖dyn c k‖ ≤ 8*‖dyn c l‖ ∧ ∃ r ≤ d, ∃ g z, Hit c l k r g z := by
  have N := no_short_of_out s l
  obtain ⟨R,b,Y,E⟩ := first_circle p (show mulAt c c l ≠ 0 from N.nonzero)
    (critical_eq l c).symm
  have L : R < d := b.lt_of_ne (fun e ↦ h (e ▸ Y))
  rcases E with e|⟨k,q,r,g,z,F,x,t,u,v⟩
  · exact (L.ne e).elim
  have A : Hit c l k r g z := ⟨q,F,by rw [x,critical_eq],t,u⟩
  have D : dist (critical k c) (critical l c) = R := A.radius.trans v.symm
  refine ⟨k,q,?_,truncate_hit A (D.trans_lt L)⟩
  have w := slope_compare N Y q one_pos le_rfl (by rw [D,one_pow,one_mul])
  linarith only [w]

end
end MandelbrotArea.Periods.Surgery.RootFloor
