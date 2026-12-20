module

public import MandelbrotArea.SurgeryRootFloorWeightedSeparation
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
# One visit with a free disk in the final block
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

/-- Near the last point, some earlier or current visit has room for
an inverse disk of radius proportional to its derivative. Only the
last block of visits enters the exclusion. -/
public theorem terminal_select :
    ∃ C : ℝ, 8 ≤ C ∧ ∀ {c : ℂ} {n t : ℕ} {r R : ℝ},
      c ∉ attracting → 0 < r → 0 < R → R ≤ r →
      r + R ≤ ‖critical n c‖ → ‖critical n c‖ + R ≤ 3*r →
      (∀ i < t, 4*r ≤ ‖critical i c‖) →
      ∃ l ≤ n, n-l ≤ t ∧ ∃ d : ℝ, 0 < d ∧ C*d*‖dyn c n‖ = R*‖dyn c l‖ ∧
        dist (critical l c) (critical n c) + d ≤ R ∧
        ∀ i < l, n-i ≤ t → d ≤ dist (critical i c) (critical l c) := by
  obtain ⟨C,q,Y⟩ := terminal_total
  refine ⟨C,q,?_⟩
  intro c n t r R s p v w a b h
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
    apply Y s p (by linarith only [b,v]) h
    intro i x
    obtain ⟨i₁,i₂,i₃⟩ := A i x
    refine ⟨i₁,i₂,i₃.trans w,?_⟩
    unfold d at i₃
    rw [dist_eq_norm] at i₃
    constructor
    · rw [norm_sub_rev] at i₃
      linarith only [a,i₃,norm_le_norm_sub_add (critical n c) (critical i c)]
    linarith only [b,i₃,norm_le_norm_sub_add (critical i c) (critical n c)]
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
