module

public import MandelbrotArea.RimReturnExteriorIndex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Weighted overlap of all averaging disks
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

variable {V A₀ D₀ W : Set ℂ}
open MeasureTheory
variable {E : Set ℂ} {δ ρ : ℝ}

namespace Domains
variable {D : ↑(domains c r U)} {J : Finset ↑(domains c r U)}

public lemma area (m : y ∈ window r U (map D)) :
    share r U (map D)*((clearance r U y)^2*π) ≤ 64*volume.real (inner D) := by
  have p := (spec D).1.clearance_pos
  have t := pow_le_pow_left₀ (show 0 ≤ clearance r U y from infDist_nonneg) (near m).1 2
  have u := mul_le_mul_of_nonneg_left t (sq_nonneg (width r (map D)))
  rw [inner,ball_area _ (div_nonneg (spec D).1.width_pos.le (by norm_num))]
  unfold share
  rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos p)]
  linarith only [mul_le_mul_of_nonneg_right u Real.pi_pos.le]

public theorem overlap (m : ∀ D ∈ J, y ∈ window r U (map D)) :
    (∑ D ∈ J, share r U (map D)) ≤ 64 := by
  rcases J.eq_empty_or_nonempty with rfl|⟨D,v⟩
  · simp
  have t : 0 < clearance r U y :=
    by linarith only [(near (m D v)).2,(spec D).1.clearance_pos]
  have s : ⋃ D ∈ J, inner D ⊆ ball y (clearance r U y) :=
    iUnion₂_subset fun _ h ↦ disk (m _ h)
  have d : (J : Set ↑(domains c r U)).PairwiseDisjoint inner :=
    fun i _ j _ e ↦ (apart e).mono (inner_subset i) (inner_subset j)
  have b := measureReal_mono (μ:=volume) s measure_ball_lt_top.ne
  rw [measureReal_biUnion_finset d (fun _ _ ↦ measurableSet_ball)
    (fun _ _ ↦ measure_ball_lt_top.ne),ball_area _ t.le] at b
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos t) Real.pi_pos)
  rw [Finset.sum_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 64))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i h ↦ area (m i h)

@[expose] public def weightedValue (D : ↑(domains c r U)) (F : ℂ → ℂ) :=
  (window r U (map D)).indicator (fun z ↦ share r U (map D)*‖F z‖)

public lemma weighted (J : Finset ↑(domains c r U)) (F : ℂ → ℂ) (y : ℂ) :
    (∑ D ∈ J, weightedValue D F y) ≤ 64*‖F y‖ := by
  classical
  let T := J.filter fun D ↦ y ∈ window r U (map D)
  have h := overlap (J:=T) (y:=y) (fun D m ↦ (Finset.mem_filter.mp m).2)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [Finset.sum_mul]
  unfold T
  rw [Finset.sum_filter]
  exact le_of_eq (Finset.sum_congr rfl fun D _ ↦ by
    unfold weightedValue
    by_cases t : y ∈ window r U (map D)
    · rw [Set.indicator_of_mem t,ite_eq_left t]
    rw [Set.indicator_of_notMem t,ite_eq_right t])

end Domains

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
