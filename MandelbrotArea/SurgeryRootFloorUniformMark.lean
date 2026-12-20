module

public import MandelbrotArea.SurgeryRootFloorWholePiece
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
# Uniform shrinkage on any inverse through a marked point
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

/-- On any available inverse of a fixed relative radius, shrinking
the target makes the whole pullback through the mark small. -/
public theorem uniform_mark (b : ℕ) (o : 0 < δ) (v : 16*δ ≤ 1) (e : 0 < η) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {c x y : ℂ} {r : ℝ} {n t : ℕ} {S : Set ℂ},
      c ∉ attracting → 0 < r → (∀ i < t, 4*r ≤ ‖critical i c‖) →
      n+1 ≤ b*t → ‖y‖ ≤ 3*r →
      Backward.Inverse c y x n (δ*r) → dist x c ≤ r^2 →
      IsPreconnected S → x ∈ S → MapsTo ((quad c)^[n]) S (ball y (τ*r)) →
      ∀ z ∈ S, dist z x < η*r^2 := by
  obtain ⟨C,u,V⟩ := marked_size b
  have P := zero_lt_one.trans_le u
  let α := min (1/2) (η/(4*C))
  have p : 0 < α := by unfold α; positivity
  have w : 4*C*α ≤ η := (le_div_iff₀' (by positivity : 0 < 4*C)).mp (min_le_right ..)
  refine ⟨δ*α,mul_pos o p,?_⟩
  rintro c x y r n t S s a H I g ⟨f,F,rfl⟩ d Y X L z Z
  have h := V s a H I g (by linarith only [mul_le_mul_of_nonneg_right v a.le]) F d
  rw [mul_right_comm δ] at L
  have j := connected_growth F (show α ≤ 1/2 from min_le_left ..) Y L X Z
  linarith only [j,mul_le_mul_of_nonneg_right h p.le,mul_le_mul_of_nonneg_right w (sq_nonneg r)]

public lemma square_close (v : 0 < μ) (p : 0 < r) (G : 4*μ ≤ ρ)
    (a : ‖x‖ ≤ μ*r) (d : dist (quad c z) (quad c x) < μ^2*r^2) :
    dist z x < ρ*r := by
  rw [quad,quad,dist_add_right,dist_eq_norm] at d
  have q := pow_le_pow_left₀ (norm_nonneg _) a 2
  have m := norm_le_norm_sub_add (z^2) (x^2)
  rw [norm_pow,norm_pow] at m
  have k : ‖z‖ < 2*μ*r := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    linarith only [d,q,m,show 0 < μ^2*r^2 by positivity]
  rw [dist_eq_norm]
  linarith only [k,a,norm_sub_le z x,mul_le_mul_of_nonneg_right G p.le,mul_pos v p]

public lemma last_middle (a : ∃ i : ℕ, t ≤ i ∧ i+t < n ∧ ‖critical i c‖ < μ*r) :
    ∃ i : ℕ, t ≤ i ∧ i+t < n ∧ ‖critical i c‖ < μ*r ∧
      ∀ j : ℕ, i < j → j+t < n → μ*r ≤ ‖critical j c‖ := by
  let I := (Finset.range n).filter (fun i ↦ t ≤ i ∧ i+t < n ∧ ‖critical i c‖ < μ*r)
  obtain ⟨i,l,o,p⟩ := a
  have u : I.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),l,o,p⟩⟩
  obtain ⟨k,K,Y⟩ := I.exists_max_image id u
  obtain ⟨b,m,z⟩ := (Finset.mem_filter.mp K).2
  refine ⟨k,b,m,z,?_⟩
  intro j e w
  exact le_of_not_gt fun q ↦ e.not_ge (Y j (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,w,q⟩))

end
end MandelbrotArea.Periods.Surgery.RootFloor
