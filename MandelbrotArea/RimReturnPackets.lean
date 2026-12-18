module

public import MandelbrotArea.RimReturnCluster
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
# Arbitrarily small clusters with uniformly tiny derivatives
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

public lemma Missing.first_small (a : Missing c) (s : InfiniteReturns c)
    (p : 0 < R) (b : 0 < B) :
    ∃ n, ‖critical n c‖ < R ∧ ‖dyn c (n+1)‖ < B ∧
      ∀ k ≤ n, size c k ≤ ‖critical n c‖ → ‖dyn c (n+1)‖ ≤ ‖dyn c k‖ := by
  obtain ⟨r,t,y⟩ := (a.sparse s).annular
  let η := min r (R/(2*10^60))
  have e : 0 < η := by unfold η;positivity
  let A := min B 1
  have u : 0 < A := lt_min b one_pos
  obtain ⟨j,h,_,d,q⟩ := frequently_atTop.mp (y _ e (min_le_left _ _) A u) 1
  have m : ∃ i, ‖critical i c‖ < R ∧ ‖dyn c (i+1)‖ < A := by
    cases j with
    | zero => omega
    | succ j =>
      rw [size,zero_start] at d
      exact ⟨j,d.trans_le ((le_div_iff₀' (by norm_num : (0:ℝ) < 2*10^60)).mp
        (min_le_right _ _)),q⟩
  obtain ⟨x,z⟩ := Nat.find_spec m
  refine ⟨_,x,z.trans_le (min_le_left _ _),?_⟩
  rintro (_|k) l w
  · change _ ≤ ‖(1:ℂ)‖
    simpa using (z.le.trans (min_le_right B 1))
  rw [size,zero_start] at w
  exact z.le.trans (le_of_not_gt (fun i ↦ Nat.find_min m l ⟨w.trans_lt x,i⟩))

/-- The derivative at every return, including the final one, is below
an arbitrary positive threshold. All earlier points of the cluster are
at greater radius, yet lie arbitrarily close on the relative scale. -/
public theorem Missing.packets (a : Missing c) (s : InfiniteReturns c)
    (e : 0 < ε) (t : 1 ≤ K) (N : ℕ) (p : 0 < R) (b : 0 < B) :
    ∃ n I, ‖critical n c‖ < R ∧ ‖dyn c (n+1)‖ < B ∧
      (I : Finset ℕ).card = N ∧ Packet c (critical n c) n ε K I := by
  obtain ⟨δ,η,d,h,H⟩ := a.cluster s e t N
  obtain ⟨n,l,m,z⟩ := a.first_small s (lt_min p d) b
  have u := norm_pos_iff.mpr (s.no_center n)
  obtain ⟨I,w,k⟩ := H u (lt_min_iff.mp l).2 le_rfl (by rw [dist_self];positivity)
    (fun i q j ↦ (z _ q j).trans (le_mul_of_one_le_left (norm_nonneg _) t))
  exact ⟨n,I,(lt_min_iff.mp l).1,m,w,k⟩

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
