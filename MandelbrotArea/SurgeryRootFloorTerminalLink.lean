module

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
# Extending a selected inverse to the end of the block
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

/-- Composition of inverse disks. Only the inner part of the last
chart is used, so the radii need match just at the center. -/
public lemma disk_compose (A : Backward.Inverse c x y l d)
    (F : Expansion.Pullback c z m r f) (e : f 0 = x)
    (p : 0 < δ) (o : δ ≤ 1/2) (v : 4*‖deriv f 0‖*δ ≤ d) :
    Backward.Inverse c z y (m+l) (r*δ) := by
  obtain ⟨g,G,b⟩ := A
  have u := Backward.narrow F p (by linarith only [o])
  let φ (w : ℂ) := (Backward.restrict f δ w - x)/(d:ℂ)
  have a (w : ℂ) (k : w ∈ Renorm.disk) : φ w ∈ Renorm.disk := by
    apply coord_inside G.pos _
    rw [mem_ball,← e,Backward.restrict]
    have K := Backward.inner p k
    have j := half_growth F (K.le.trans o)
    have B : 0 < ‖deriv f 0‖ := pos_of_mul_pos_right
      ((F.slope Charts.center_mem).symm ▸ F.pos) (norm_nonneg _)
    exact j.trans_lt ((mul_lt_mul_of_pos_left K (by positivity)).trans_le v)
  refine ⟨g ∘ φ,⟨u.pos,?_,?_⟩,?_⟩
  · exact fun w k ↦ (G.ana _ (a w k)).comp (((u.ana w k).sub analyticAt_const).div_const)
  · intro w k
    rw [comp_apply,iterate_add_apply,G.solves _ (a w k)]
    unfold φ
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr G.pos.ne'),add_sub_cancel,u.solves _ k]
  simp [φ,Backward.restrict,e,b]

public lemma terminal_link (s : c ∉ attracting) (p : 0 < r)
    (a : ‖critical n c‖ ≤ 3*r) (h : ∀ i < t, 4*r ≤ ‖critical i c‖)
    (b : l ≤ n) (w : n-l ≤ t)
    (A : Backward.Inverse c (critical l c) c l d) (v : 0 < δ) (o : δ ≤ 1/2)
    (J : 4*(r*δ)*‖dyn c l‖ ≤ d*‖dyn c n‖) :
    Backward.Inverse c (critical n c) c n (δ*r) := by
  have V : (quad c)^[n-l] (critical l c) = critical n c := by
    rw [critical_eq,← iterate_add_apply,Nat.sub_add_cancel b,critical_eq]
  have Q (i) (k : i < n-l) : r ≤ dist (critical i c) (critical n c) := by
    rw [dist_eq_norm]
    linarith only [h i (k.trans_le w),a,norm_le_norm_sub_add (critical i c) (critical n c)]
  obtain ⟨f,F,u⟩ := land p V Q
  have M := F.slope Charts.center_mem
  rw [u] at M
  have D := dyn_add c l (n-l)
  rw [Nat.sub_add_cancel b,(state _ _ _).2.deriv] at D
  change dyn c n = mulAt c (critical l c) (n-l) * dyn c l at D
  have Y : ‖dyn c n‖*‖deriv f 0‖ = r*‖dyn c l‖ := by
    rw [D,norm_mul,mul_right_comm,M]
  have Z : 4*‖deriv f 0‖*δ ≤ d := by
    apply le_of_mul_le_mul_left _ (Backward.regular (no_short_of_out s n) n le_rfl)
    linarith only [J,congrArg (fun x : ℝ ↦ x*δ) Y]
  have W := disk_compose A F u v o Z
  rwa [Nat.sub_add_cancel b,mul_comm r] at W

end
end MandelbrotArea.Periods.Surgery.RootFloor
