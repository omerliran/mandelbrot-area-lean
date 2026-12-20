module

public import MandelbrotArea.SurgeryRootFloorPassagePull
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
# Comparison at the last small visit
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

public theorem passage_exit (b : ℕ) (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c : ℂ} {n i t : ℕ} {r : ℝ},
      c ∉ attracting → 0 < r → n+1 ≤ (b+1)*t →
      Passage c (critical n c) t r B →
      i < n → ‖critical i c‖ < r →
      (∀ j : ℕ, i < j → j+t < n → r ≤ ‖critical j c‖) →
      ‖dyn c (i+1)‖ ≤ C*(r*‖dyn c n‖) := by
  obtain ⟨τ,U,P⟩ := passage_pull b (2*(B+1)) (sq_pos_of_pos one_pos)
  obtain ⟨C,a,G⟩ := outer_mark (b+1) B
  let δ := min (1/16) (τ/4)
  have W : 0 < δ := by unfold δ; positivity
  have E : δ ≤ 1/16 := min_le_left ..
  have V : δ ≤ τ/4 := min_le_right ..
  refine ⟨C/δ,(le_div_iff₀ W).mpr (by linarith only [a,E]),?_⟩
  intro c n i t r s p I H l k L
  have f : t ≤ i := le_of_not_gt fun y ↦ by linarith only [H.1 i y,p,k]
  obtain ⟨g,Y,Z⟩ := passage_last P s p one_pos I H f l
    (fun j d w ↦ by simpa only [one_mul] using L j d w) W
    (by linarith only [E]) (by linarith only [V])
  have A : dist (g 0) c ≤ r^2 := by
    rw [Z,square_distance]
    exact pow_le_pow_left₀ (norm_nonneg _) k.le _
  have q := G s p H.1 (show n-(i+1)+1 ≤ (b+1)*t by omega)
    H.size (by linarith only [mul_le_mul_of_nonneg_right E p.le]) Y A
  have F := Y.slope Charts.center_mem
  rw [Z] at F
  have M := dyn_add c (i+1) (n-(i+1))
  rw [Nat.sub_add_cancel l, (state _ _ _).2.deriv] at M
  change dyn c n = mulAt c (critical (i+1) c) (n-(i+1)) * dyn c (i+1) at M
  have T : δ*r*‖dyn c (i+1)‖ = ‖dyn c n‖*‖deriv g 0‖ := by
    rw [M,norm_mul,mul_right_comm _ ‖dyn c (i+1)‖,F]
  rw [div_mul_eq_mul_div,le_div_iff₀ W]
  apply le_of_mul_le_mul_left _ p
  linarith only [T,mul_le_mul_of_nonneg_left q (norm_nonneg (dyn c n))]

end
end MandelbrotArea.Periods.Surgery.RootFloor
