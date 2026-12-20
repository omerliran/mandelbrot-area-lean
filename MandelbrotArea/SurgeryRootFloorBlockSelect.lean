module

public import MandelbrotArea.SurgeryRootFloorTinyTotal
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
# Uniform selection on a full target disk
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

/-- Bound the sum also at targets close to zero. Farther out,
reduce to an annulus whose scale can vary with the target. -/
public theorem block_total :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c : ℂ} {n t : ℕ} {r R : ℝ} {I : Finset ℕ},
      c ∉ attracting → 0 < r → 0 < R → 32*R ≤ r → ‖critical n c‖+R ≤ 3*r →
      (∀ i < t, 4*r ≤ ‖critical i c‖) →
      (∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧ dist (critical i c) (critical n c) ≤ R) →
      (∑ i ∈ I, ‖dyn c i‖) ≤ C*‖dyn c n‖ := by
  obtain ⟨C,o,W⟩ := terminal_total
  refine ⟨C,o,?_⟩
  intro c n t r R I s p y w q H G
  by_cases h : 8*‖critical n c‖ ≤ r
  · refine le_trans (tiny_total p H (n:=n) (by linarith only [p,h]) ?_)
      (mul_le_mul_of_nonneg_right (by linarith only [o]) (norm_nonneg _))
    intro i e
    obtain ⟨a,b,d⟩ := G i e
    rw [dist_eq_norm] at d
    exact ⟨a,b,by linarith only [h,w,p,d,norm_le_norm_sub_add (critical i c) (critical n c)]⟩
  let ρ := min r (‖critical n c‖/2)
  have u : ρ ≤ r := min_le_left ..
  have b : ρ+R ≤ ‖critical n c‖ := by
    have z : ρ ≤ ‖critical n c‖/2 := min_le_right ..
    linarith only [z,w,h,p]
  have v : ‖critical n c‖+R ≤ 3*ρ := by
    unfold ρ
    rcases min_choice r (‖critical n c‖/2) with e|e <;> rw [e] <;> linarith only [q,h,w,p]
  have A : R ≤ ρ := by linarith only [b,v]
  apply W s (y.trans_le A) (by linarith only [v,y])
    (fun i l ↦ by linarith only [u,H i l])
  intro i e
  obtain ⟨a,k,d⟩ := G i e
  refine ⟨a,k,d.trans A,?_⟩
  rw [dist_eq_norm] at d
  constructor
  · rw [norm_sub_rev] at d
    linarith only [d,b,norm_le_norm_sub_add (critical n c) (critical i c)]
  linarith only [v,d,norm_le_norm_sub_add (critical i c) (critical n c)]

public theorem block_select :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c : ℂ} {n t : ℕ} {r R : ℝ},
      c ∉ attracting → 0 < r → 0 < R → 32*R ≤ r → ‖critical n c‖+R ≤ 3*r →
      (∀ i < t, 4*r ≤ ‖critical i c‖) →
      ∃ l ≤ n, n-l ≤ t ∧ ∃ d : ℝ, 0 < d ∧ C*d*‖dyn c n‖ = R*‖dyn c l‖ ∧
        dist (critical l c) (critical n c) + d ≤ R ∧
        ∀ i < l, n-i ≤ t → d ≤ dist (critical i c) (critical l c) := by
  obtain ⟨C,q,Y⟩ := block_total
  refine ⟨C,q,?_⟩
  intro c n t r R s p v w b h
  let D := ‖dyn c n‖
  have z := Backward.regular (no_short_of_out s n)
  have u : 0 < D := z _ le_rfl
  have e : 0 < C := by linarith only [q]
  let d (i : ℕ) := dist (critical i c) (critical n c)
  let I := (Finset.range (n+1)).filter (fun i ↦ n-i ≤ t ∧ d i ≤ R)
  let W (i : ℕ) := R/(C*D)*‖dyn c i‖
  have m : d n = 0 := dist_self _
  have y : n ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega),by omega,m.trans_le v.le⟩
  have A (i) (x : i ∈ I) : i ≤ n ∧ n-i ≤ t ∧ d i ≤ R :=
    ⟨Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp x).1),
      (Finset.mem_filter.mp x).2⟩
  have T : (∑ i ∈ I, ‖dyn c i‖) ≤ C*D := by
    exact Y s p v w b h A
  have L : ∑ i ∈ I, W i ≤ R := by
    unfold W
    rw [← Finset.mul_sum,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left T v.le
  have P (i) (x : i ∈ I) : 0 < W i := mul_pos (by positivity) (z _ (A i x).1)
  obtain ⟨l,f,g,G⟩ := weighted_separation d W (fun i x ↦ (P i x).le) y m
  refine ⟨l,(A l f).1,(A l f).2.1,W l,P l f,?_,g.trans L,?_⟩
  · change C*(R/(C*D)*‖dyn c l‖)*D = _
    field_simp
  intro i V U
  have a₀ : d l + W l ≤ d i := by
    by_cases J : d i ≤ R
    · exact G i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        ((V.trans_le (A l f).1).trans (Nat.lt_succ_self _)),U,J⟩) V
    exact (g.trans L).trans (le_of_not_ge J)
  unfold d at a₀
  linarith only [a₀,dist_triangle (critical i c) (critical l c) (critical n c)]

end
end MandelbrotArea.Periods.Surgery.RootFloor
