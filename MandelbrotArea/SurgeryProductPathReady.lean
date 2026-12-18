module

public import MandelbrotArea.SurgeryProductPathForce
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Local records can start a new block without a relative clearance assumption
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace ProductPath

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open InnerBridge ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts
open PrefixPacking
open LocalProduct
variable {θ γ : ℝ}
open ResidualProduct

public lemma ready (s : c ∉ attracting) (k : 1 ≤ K) (p : 0 < d)
    (b : ResidualProduct.Budget c n K d) (u : m ≤ n)
    (h : 2 ≤ H) (a : H*Span.scaleCost ≤ A) (r : Record c m d H T) (q : ℕ) :
    Reach c d (1/(A*K)) T (q+1) m := by
  have v := one_pos.trans_le k
  have t : 0 < H := by linarith only [h]
  have w := one_pos.trans_le Span.scale_one
  have Z := r.allowed s b u k t
  rw [← critical_eq] at Z
  have o : 1/(A*K) ≤ 1/(K*Span.scaleCost*H) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a v.le]
  apply Reach.more (q:=1) _ (by omega)
  apply Reach.step Reach.start (Nat.zero_le _)
  intro i j l e
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right o p.le)
    (norm_nonneg _)) (Z _ _ (by omega) e)

public lemma latest (r : Reach c d σ T q m) (l : m ≤ n) :
    ∃ z ≤ n, Reach c d σ T q z ∧ ∀ i ≤ n, Reach c d σ T q i → i ≤ z := by
  let L := (Finset.range (n+1)).filter fun i ↦ Reach c d σ T q i
  have e : L.Nonempty := ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),r⟩⟩
  obtain ⟨w,g⟩ := Finset.mem_filter.mp (L.max'_mem e)
  exact ⟨_,Nat.le_of_lt_succ (Finset.mem_range.mp w),g,
    fun _ l k ↦ L.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),k⟩)⟩

end ProductPath

end
end MandelbrotArea.Periods.Surgery
