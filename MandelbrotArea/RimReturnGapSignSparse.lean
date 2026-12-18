module

public import MandelbrotArea.RimReturnGapSignPack
import Ray.Analytic.Log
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
# Arbitrarily many sign positions have no comparable auxiliary value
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

namespace SignCross
open Rescaling Rescaling.Span Coupled
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def Exposed (c : ℂ) (k : ℕ) (R r : ℝ) (Y : ℂ → ℂ) (i : ℕ) (T : ℝ) :=
  i < k ∧ Sign c r Y i ∧ ¬ Supported c R Y i T

public theorem exposed (s : InfiniteReturns c) (f : ¬Ample c) (b : 1 ≤ A)
    (t : 1 ≤ B) (y : 1 ≤ T) (m : ℕ) :
    ∀ᶠ k in atTop, ∀ {n : ℕ} {L R r D η : ℝ} {Y : ℂ → ℂ} {a : ℂ},
      Guided c n k L η → Mark c (Y c) k L A → clear c R k → Pull c R k Y →
      0 < D → r + D ≤ R → r ≤ B*D → dist a c + D ≤ r → critical k a = 0 →
      ∃ I : Finset ℕ, m < I.card ∧ ∀ i ∈ I, Exposed c k R r Y i T := by
  classical
  obtain ⟨N,Q⟩ := exists_nat_gt ((4*separation (2*B) T*B)^2)
  filter_upwards [many s f b t (m+N)] with k F
  intro n L R r D η Y a h z v g o u w J e
  obtain ⟨I,l,W⟩ := F h z v g o u w J e
  let S := I.filter fun i ↦ Supported c R Y i T
  have E : Core c R r D (2*B) := ⟨o,by linarith only [u],by linarith only [w]⟩
  have K : (S.card:ℝ) ≤ (4*separation (2*B) T*B)^2 := by
    apply reference_count y t E w v g
    intro i m
    obtain ⟨a₀,a₁⟩ := Finset.mem_filter.mp m
    exact ⟨(W i a₀).1,(W i a₀).2,a₁⟩
  have V : S.card < N := by exact_mod_cast K.trans_lt Q
  have M := Finset.card_le_card_sdiff_add_card (s:=I) (t:=S)
  refine ⟨I \ S,by omega,?_⟩
  intro i m
  obtain ⟨x,r⟩ := Finset.mem_sdiff.mp m
  exact ⟨(W i x).1,(W i x).2,fun d ↦ r (Finset.mem_filter.mpr ⟨x,d⟩)⟩

public theorem Exposed.covers (h : Exposed c k R r Y i T) (g : Pull c R k Y)
    (d : z ≠ 0) (e : z ≠ 1) (p : 1 ≤ T * ‖z‖) (u : ‖z‖ ≤ T) :
    ∃ x ∈ ball c R, critical i x = z * (quad x)^[i] (Y x) := by
  by_contra! W
  apply h.2.2
  refine ⟨fun x ↦ z * (quad x)^[i] (Y x),analyticOnNhd_const.mul
    (Coupled.shift g h.1.le).ana,fun _ y ↦ mul_ne_zero d (g.simple_root h.1 y),W,?_,?_,?_⟩
  · intro x b V
    apply e
    apply mul_right_cancel₀ (g.simple_root h.1 b)
    rw [one_mul]
    exact V.symm
  · rw [norm_mul,← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) p
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right u (norm_nonneg _)

end SignCross

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
