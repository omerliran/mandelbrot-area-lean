module

public import MandelbrotArea.RimReturnClusterStep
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
# Clusters of preceding critical returns with rapid derivative growth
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

/-- All the recovered times precede n and lie just outside the circle
about 0 through w. Derivative growth holds for every ordered pair. -/
@[expose] public def Packet (c w : ℂ) (n : ℕ) (ε K : ℝ) (I : Finset ℕ) :=
  (∀ i ∈ I, i < n ∧ ‖w‖ < ‖critical i c‖ ∧ dist (critical i c) w < ε*‖w‖ ∧
    K*‖dyn c (i+1)‖ < ‖dyn c (n+1)‖) ∧
  (∀ i ∈ I, ∀ j ∈ I, i < j → K*‖dyn c (i+1)‖ < ‖dyn c (j+1)‖)

public theorem Missing.cluster (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (t : 1 ≤ K) (N : ℕ) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∀ {n w}, 0 < ‖w‖ → ‖w‖ < δ →
      ‖w‖ ≤ ‖critical n c‖ → dist (critical n c) w ≤ η*‖w‖ →
      (∀ k ≤ n, size c k ≤ ‖w‖ → ‖dyn c (n+1)‖ ≤ K*‖dyn c k‖) →
      ∃ I : Finset ℕ, I.card = N ∧ Packet c w n ε K I := by
  induction N with
  | zero =>
    exact ⟨1,1,one_pos,one_pos,fun _ _ _ _ _ ↦ ⟨∅,rfl,by simp [Packet]⟩⟩
  | succ N ih =>
    obtain ⟨δ,η,b,p,H⟩ := ih
    obtain ⟨δ₀,η₀,z,l,D⟩ := a.cluster_step s (lt_min e p) (zero_lt_one.trans_le t)
    refine ⟨min δ δ₀,η₀,lt_min b z,l,?_⟩
    intro n w o q y v u
    obtain ⟨j,r,x,X,W⟩ := D o (lt_min_iff.mp q).2 y v u
    have k := (le_mul_of_one_le_left (norm_nonneg _) t).trans_lt W
    have h := X.trans_le (mul_le_mul_of_nonneg_right (min_le_left ε η) o.le)
    have h₀ := X.trans_le (mul_le_mul_of_nonneg_right (min_le_right ε η) o.le)
    obtain ⟨I,i,F,G⟩ := H o (lt_min_iff.mp q).1 x.le h₀.le
      (fun m b₀ e₀ ↦ k.le.trans (u m (b₀.trans r.le) e₀))
    have M : j ∉ I := fun m ↦ (F _ m).1.false
    refine ⟨insert j I,by rw [Finset.card_insert_of_notMem M,i],?_,?_⟩
    · intro m f
      rcases Finset.mem_insert.mp f with rfl|g
      · exact ⟨r,x,h,W⟩
      obtain ⟨b₀,e₀,t₀,y₀⟩ := F m g
      exact ⟨b₀.trans r,e₀,t₀,y₀.trans k⟩
    intro m f l₀ g a₀
    rcases Finset.mem_insert.mp g with rfl|g
    · exact (F _ ((Finset.mem_insert.mp f).resolve_left a₀.ne)).2.2.2
    exact G _ ((Finset.mem_insert.mp f).resolve_left (a₀.trans (F _ g).1).ne) _ g a₀

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
