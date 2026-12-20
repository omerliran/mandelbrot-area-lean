module

public import MandelbrotArea.SurgeryRootFloorEndFloor
public import MandelbrotArea.SurgeryRootFloorLateExit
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
# Removing the middle clearance by descent in the number of blocks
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

/-- Without a controlled component the entire orbit through n
stays above a fixed fraction of r. Only the first block is tested
and only the terminal exit derivative is assumed bounded. -/
public theorem full_floor (b : ℕ) (a : 1 ≤ K) :
    ∃ μ D : ℝ, 0 < μ ∧ μ ≤ 1 ∧ 0 < D ∧
      ∀ {c : ℂ} {n t : ℕ} {r : ℝ}, c ∉ attracting → 0 < r →
      n+1 ≤ b*t → (∀ i < t, 4*r ≤ ‖critical i c‖) → ‖critical n c‖ ≤ 2*r →
      ‖dyn c (n+1)‖ ≤ K → MissesScore c t n D →
      ∀ i ≤ n, μ*r ≤ ‖critical i c‖ := by
  induction b generalizing K with
  | zero =>
    exact ⟨1,1,one_pos,le_rfl,one_pos,fun _ _ i ↦ by simp at i⟩
  | succ b ih =>
    obtain ⟨C,D,u,v,Q⟩ := end_floor (b+1) a
    obtain ⟨A,p,F⟩ := late_exit b
    have y := one_le_mul_of_one_le_of_one_le p (one_le_mul_of_one_le_of_one_le u a)
    obtain ⟨μ,B,j,m,_,J⟩ := ih y
    obtain ⟨E,T,g,_,G⟩ := end_floor (b+1) y
    let δ := min μ (min (1/C) (1/E))
    have V := zero_lt_one.trans_le u
    have P := zero_lt_one.trans_le g
    have e : 0 < δ := by unfold δ; positivity
    have l₀ : δ ≤ μ := min_le_left ..
    have w := l₀.trans m
    refine ⟨δ,max D (max T B),e,w,v.trans_le (le_max_left ..),?_⟩
    intro c n t r s z I H X k W i o
    have U := Q s z I H k (W.trim le_rfl (le_max_left ..))
    rcases o.eq_or_lt with q|q
    · subst i
      have d : δ ≤ 1/C := (min_le_right ..).trans (min_le_left ..)
      exact (mul_le_mul_of_nonneg_right d z.le).trans
        (by rw [one_div,inv_mul_eq_div]; exact U.1)
    by_cases b₁ : r ≤ ‖critical i c‖
    · exact (mul_le_of_le_one_left z.le w).trans b₁
    have b₂ := lt_of_not_ge b₁
    have f : t ≤ i := le_of_not_gt fun x ↦ by linarith only [H i x,b₂,z]
    have R (l : ℕ) (L : l < n) (b₃ : ‖critical l c‖ < r)
        (Y : ∀ j : ℕ, l < j → j+t < n → 1*r ≤ ‖critical j c‖) :
        ‖dyn c (l+1)‖ ≤ A*(C*K) :=
      (F s z I H X L b₃ (fun j a b ↦ by simpa using Y j a b)).trans
        (mul_le_mul_of_nonneg_left U.2 (zero_le_one.trans p))
    by_cases L : i+t < n
    · obtain ⟨l,x,t₀,b₃,Y⟩ := last_middle (c:=c) (μ:=1) (r:=r)
        ⟨i,f,L,by simpa using b₂⟩
      have e₀ : i ≤ l := le_of_not_gt fun w ↦ b₂.not_ge (by simpa using Y i w L)
      have b₄ : ‖critical l c‖ < r := by simpa using b₃
      have K₀ := R l (by omega) b₄ Y
      rw [Nat.succ_mul] at I
      have C₀ := J s z (show l+1 ≤ b*t by omega) H (by linarith only [b₄,z])
        K₀ (W.trim (by omega) ((le_max_right ..).trans (le_max_right ..)))
      exact (mul_le_mul_of_nonneg_right l₀ z.le).trans (C₀ i e₀)
    have K₀ := R i q b₂ (fun _ _ _ ↦ by omega)
    have V₀ := G s z (show i+1 ≤ (b+1)*t by omega) H K₀
      (W.trim o ((le_max_left ..).trans (le_max_right ..)))
    have d : δ ≤ 1/E := (min_le_right ..).trans (min_le_right ..)
    exact (mul_le_mul_of_nonneg_right d z.le).trans
      (by rw [one_div,inv_mul_eq_div]; exact V₀.1)

end
end MandelbrotArea.Periods.Surgery.RootFloor
