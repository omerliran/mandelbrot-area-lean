module

public import MandelbrotArea.SurgeryRootFloorPassageTotal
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
# Selecting and linking a separated inverse from a bound on derivative mass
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


public theorem select_from_mass (s : c ∉ attracting) (v : 0 < R) (q : 8 ≤ C)
    (Y : ∀ {I : Finset ℕ}, (∀ i ∈ I, i ≤ n ∧ n-i ≤ t ∧
      dist (critical i c) (critical n c) ≤ R) → (∑ i ∈ I, ‖dyn c i‖) ≤ C*‖dyn c n‖) :
      ∃ l ≤ n, n-l ≤ t ∧ ∃ d : ℝ, 0 < d ∧ C*d*‖dyn c n‖ = R*‖dyn c l‖ ∧
        dist (critical l c) (critical n c) + d ≤ R ∧
        ∀ i < l, n-i ≤ t → d ≤ dist (critical i c) (critical l c) := by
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
    exact Y A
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

public lemma link_inverse (s : c ∉ attracting) (b : l ≤ n)
    (H : Backward.Inverse c (critical n c) (critical l c) (n-l) r)
    (A : Backward.Inverse c (critical l c) c l d) (v : 0 < δ) (o : δ ≤ 1/2)
    (J : 4*(r*δ)*‖dyn c l‖ ≤ d*‖dyn c n‖) :
    Backward.Inverse c (critical n c) c n (δ*r) := by
  obtain ⟨f,F,u⟩ := H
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
