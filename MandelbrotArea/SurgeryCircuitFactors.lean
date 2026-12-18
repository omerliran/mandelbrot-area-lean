module

public import MandelbrotArea.SurgeryCircuitTail
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecificLimits.Basic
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
# The zeros of a tail by exact period and net multiplicity
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Circuit

open scoped ComplexConjugate
open Visits
open ReturnJet

variable {p : ℂ} {q : ℕ} {W : Set ℂ} {F G : ℂ → ℂ}

open Cluster
open scoped Classical
variable {H : ↑components} {I W₀ : Finset (↑components)}

@[expose] public def ratioBlock (c : ℂ) (n i : ℕ)
    (I : Finset (↑components)) (x : ℂ) : ℂ :=
  ∏ V ∈ I, ((x-(central V).val)/(c-(central V).val))^(n/period V-i/period V)

public lemma ratio_analytic (c : ℂ) (n i : ℕ) (I : Finset (↑components)) (x : ℂ) :
    AnalyticAt ℂ (ratioBlock c n i I) x := by
  induction I using Finset.induction_on with
  | empty => unfold ratioBlock; simp only [Finset.prod_empty]; exact analyticAt_const
  | @insert V I h ih =>
    unfold ratioBlock
    simp only [Finset.prod_insert h]
    apply AnalyticAt.mul _ ih
    simp only [div_eq_mul_inv]
    exact ((analyticAt_id.sub analyticAt_const).mul analyticAt_const).fun_pow _

public lemma ratio_nonzero (s : c ∉ attracting) (n i : ℕ)
    (u : ∀ V ∈ I, x ≠ (central V).val) : ratioBlock c n i I x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun V h ↦
    pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr (u V h)) (sub_center s V))

public lemma ratio_base (s : c ∉ attracting) (n i : ℕ) (I : Finset (↑components)) :
    ratioBlock c n i I c = 1 :=
  Finset.prod_eq_one fun V _ ↦ by rw [div_self (sub_center s V),one_pow]

public lemma ratio_norm (c x : ℂ) (n i : ℕ) (I : Finset (↑components)) :
    ‖ratioBlock c n i I x‖ = ∏ V ∈ I,
      (dist x (central V).val / dist c (central V).val)^(n/period V-i/period V) := by
  simp only [ratioBlock,norm_prod,norm_pow,norm_div,dist_eq_norm]

public lemma ratio_influence (c : ℂ) (n : ℕ) (H : ↑components) (I : Finset (↑components)) :
    ‖ratioBlock c n (n%period H) I (central H)‖ = influence c n H I :=
  ratio_norm _ _ _ _ _

public lemma ratio_split (o : I ⊆ W₀) (c x : ℂ) (n i : ℕ) :
    ratioBlock c n i W₀ x = ratioBlock c n i (W₀ \ I) x * ratioBlock c n i I x :=
  (Finset.prod_sdiff o).symm

public lemma block_ratio (j : i ≤ n) (c x : ℂ) (I : Finset (↑components)) :
    Cluster.block c n I x = ratioBlock c n i I x * Cluster.block c i I x := by
  rw [Cluster.block,ratioBlock,Cluster.block,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro V _
  rw [Cluster.piece,Cluster.piece,← pow_add,Nat.sub_add_cancel (Nat.div_le_div_right j)]

public lemma tail_ratio (s : c ∉ attracting) (j : i ≤ n) (v : dyn x i ≠ 0) :
    tail n i x = ratioBlock c n i (cutoff n) x * tail n i c := by
  apply mul_left_cancel₀ v
  rw [← tail_eq j,Distortion.whole s (le_refl n) x,Distortion.whole s j x,
    block_ratio j,tail_eq j c]
  ring

end Circuit

end
end MandelbrotArea.Periods.Surgery
