module

public import MandelbrotArea.SurgeryRootFloorReflectedPull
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
# Uniform inverse disks before and after a small visit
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

public theorem last_piece (P : PullSmall b (h/2) (μ^2) τ)
    (s : c ∉ attracting) (p : 0 < r) (v : 0 < μ)
    (I : n+1 ≤ (b+1)*t) (H : ∀ i < t, 4*r ≤ ‖critical i c‖)
    (A : ‖critical n c‖+h*r ≤ 3*r)
    (u : t ≤ i) (m : i < n)
    (B : ∀ j : ℕ, i < j → j+t < n → μ*r ≤ ‖critical j c‖)
    (D : 0 < δ) (G : 2*δ ≤ h) (J : 2*δ ≤ τ) :
    Backward.Inverse c (critical n c) (critical (i+1) c) (n-(i+1)) (δ*r) := by
  by_contra no
  have W : ¬ Backward.Inverse c (critical n c) (critical (n-(n-(i+1))) c)
      (n-(i+1)) (δ*r) := by rwa [Nat.sub_sub_self m]
  obtain ⟨k,z,g,y,Y⟩ := ContactsAtScale.first (mul_pos D p) (Nat.sub_le _ _) W
  have L : dist (critical n c) (critical n c) + δ*r ≤ h/2*r := by
    rw [dist_self,zero_add]
    gcongr
    linarith only [G]
  obtain ⟨l,e⟩ := reflected_pull P s p v I H A Y (by omega) L
    (by linarith only [mul_le_mul_of_nonneg_right J p.le])
  exact e.not_ge (B _ (by omega) (by omega))

/-- If the middle avoids zero, select a free disk at the end and
then exclude the contacts in all previous blocks by connectedness. -/
public theorem whole_piece (P : PullSmall b (h/2) (μ^2) τ)
    (hp : 0 < h) (U : 0 < τ) (v : 0 < μ) (V : μ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ 16*δ ≤ 1 ∧
      ∀ {c : ℂ} {n t : ℕ} {r : ℝ}, c ∉ attracting → 0 < r →
      n+1 ≤ (b+1)*t → (∀ i < t, 4*r ≤ ‖critical i c‖) →
      ‖critical n c‖+h*r ≤ 3*r →
      (∀ i : ℕ, t ≤ i → i+t < n → μ*r ≤ ‖critical i c‖) →
      Backward.Inverse c (critical n c) c n (δ*r) := by
  obtain ⟨C,M,Z⟩ := block_select
  let σ := min (1/32) (min (h/2) (τ/2))
  have W : 0 < σ := by unfold σ; positivity
  have c₀ : 0 < C := by linarith only [M]
  have L : σ ≤ 1/32 := min_le_left ..
  have G : σ ≤ h/2 := (min_le_right ..).trans (min_le_left ..)
  have F : σ ≤ τ/2 := (min_le_right ..).trans (min_le_right ..)
  have K : σ/(4*C) ≤ 1/16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [L,M]
  refine ⟨σ/(4*C),by positivity,by linarith only [K],?_⟩
  intro c n t r s p I H A B
  have a := mul_pos hp p
  have Q := mul_le_mul_of_nonneg_right G p.le
  obtain ⟨l,o,j,d,D,Y,T,E⟩ := Z s p (mul_pos W p)
    (by linarith only [mul_le_mul_of_nonneg_right L p.le]) (by linarith only [A,Q,a]) H
  refine terminal_link (d:=d) s p (by linarith only [A,a]) H o j ?_
    (by positivity) (by linarith only [K]) ?_
  swap
  · apply le_of_mul_le_mul_left _ c₀
    apply le_of_eq
    calc
      _ = σ*r*‖dyn c l‖ := by field_simp
      _ = _ := by rw [← Y, mul_assoc C d]
  by_contra no
  obtain ⟨k,q,g,z,y⟩ := inverse_obstruction D no
  have m : t < n-k := lt_of_not_ge fun w ↦ y.interior.not_ge (E k q w)
  obtain ⟨k₀,e⟩ := reflected_pull P s p v I H A y m (T.trans Q)
    (by linarith only [T,mul_le_mul_of_nonneg_right F p.le,
      dist_nonneg (x:=critical l c) (y:=critical n c)])
  apply e.not_ge
  by_cases t₀ : t ≤ l-k-1
  · exact B _ t₀ (by omega)
  linarith only [H (l-k-1) (by omega),p,mul_le_of_le_one_left p.le V]

end
end MandelbrotArea.Periods.Surgery.RootFloor
