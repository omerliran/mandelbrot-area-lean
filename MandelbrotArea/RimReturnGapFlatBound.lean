module

public import MandelbrotArea.RimReturnGapFlatSeparated
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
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
# A packing bound for strict suffix records carrying a sign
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}
namespace PhaseFlat
open Rescaling Rescaling.Span RootRing SignCross
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem bounded (b : 1 ≤ A) (t : 1 ≤ B) (η : ℝ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∃ N : ℕ, ∀ {c : ℂ} {n k : ℕ} {L R r D ρ : ℝ}
      {Y : ℂ → ℂ} {I : Finset ℕ}, InfiniteReturns c → Scene c n k L η A R Y →
      0 < D → r+D ≤ R → r ≤ B*D → ρ+D ≤ r →
      (∀ i ∈ I, i < k ∧ Suffix c k i T ∧ Sign c ρ Y i) → I.card ≤ N := by
  obtain ⟨T,C,u,v,G⟩ := separated b t η
  obtain ⟨N,z⟩ := exists_nat_gt ((4*C*B)^2)
  refine ⟨T,u,N+1,?_⟩
  intro c n k L R r D ρ Y I s h p w e y a
  rcases I.eq_empty_or_nonempty with rfl|m
  · simp
  let j := I.min' m
  have M := I.min'_mem m
  let J := I.erase j
  choose! X x F using fun i g ↦ (a i g).2.2
  have f (i) (o : i ∈ I) : dist (X i) c + D ≤ r := by
    linarith only [y,mem_closedBall.mp (x i o)]
  have H (l) (l₀ : l ∈ J) (i) (i₀ : i ∈ J) (L₀ : l < i) :
      D ≤ C*dist (X i) (X l) := by
    obtain ⟨u₀,v₀⟩ := Finset.mem_erase.mp i₀
    have E := Finset.mem_of_mem_erase l₀
    have P : j < i := lt_of_le_of_ne (I.min'_le i v₀) u₀.symm
    have K := (a i v₀).1
    have Q := (a _ M).2.1 _ P K
    refine G s h p w e (f _ E) (f _ v₀) L₀ K ?_ ?_ (F _ E) (F _ v₀)
    · exact fun r g h ↦ (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans_lt
        ((a i v₀).2.1 r g h)
    exact (mul_le_mul_of_nonneg_left (h.guided.earlier j (P.trans K).le)
      (zero_le_one.trans u)).trans_lt Q
  have W : ∑ _i ∈ J, D^2 ≤ (4*C*(B*D))^2 := by
    have o := one_pos.trans_le t
    apply Gap.pack (X:=fun i ↦ X i-c) (W:=fun _ ↦ D) (by positivity)
      (zero_le_one.trans v) (fun _ _ ↦ p.le)
    · intro i g
      rw [← dist_eq_norm]
      linarith only [f _ (Finset.mem_of_mem_erase g),e,p]
    · intro _ _
      rw [← mul_assoc]
      exact le_mul_of_one_le_left p.le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) v) t)
    intro i g j r l
    rw [dist_sub_right]
    rcases lt_or_gt_of_ne l with h|h
    · rw [dist_comm]
      exact H _ g _ r h
    exact H _ r _ g h
  have Z : (J.card : ℝ) ≤ (4*C*B)^2 := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    rw [← mul_pow,mul_assoc (4*C)]
    simpa using W
  have U : J.card < N := by exact_mod_cast Z.trans_lt z
  rw [← Finset.card_erase_add_one M]
  exact Nat.succ_le_succ U.le

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
