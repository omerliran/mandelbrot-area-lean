module

public import MandelbrotArea.RimReturnGapBranchesCompatible
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Combinatorics.Pigeonhole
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
# Descent through one inverse branch at a weak visit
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
namespace RigidReturn
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open Rotor
variable {θ ν σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

namespace Sweep
open Extension ContactsAtScale
variable {r₀ d₀ : ℝ} {V U : Set ℂ}

namespace Branches
open Packet
variable {l₀ a₁ a₂ : ℕ}

public lemma contact (S : InfiniteReturns c) (e : 16*‖dyn c n‖ ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ ‖dyn c m‖ ≤ 8*‖dyn c n‖ ∧
      dist (critical m c) (critical n c) ≤ 8*‖dyn c n‖*dist (critical n c) c ∧
      ∃ R g v, ContactsAtScale.Hit c n m R g v := by
  have i : 0 < n := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d] at e
    norm_num [dyn,mulAt,orbit] at e
  let R := 4*‖c‖*‖dyn c n‖+1
  have p₀ : 0 < R := by unfold R; positivity
  have F : ¬ Backward.Inverse c (critical n c) c n R := by
    intro Q
    have Z : 4*‖c‖*‖dyn c n‖+1 ≤ 4*‖c‖*‖dyn c n‖ := Q.slope i
    linarith only [Z]
  have s := no_short S n
  obtain ⟨m,l,D,f,g,v,_,Q,w,q,z,Y,b⟩ := obstruction s p₀ F
  have U := stop_distance Q q z
  have N : ‖dyn c m‖ ≤ 8*‖dyn c n‖ := by
    have W := slope_compare s ⟨f,Y,b⟩ l one_pos le_rfl (by rw [U];simp)
    norm_num at W
    exact W
  have J : 0 < m := by
    by_contra! d
    rw [Nat.eq_zero_of_le_zero d] at N
    have H : ‖dyn c 0‖ = 1 := by simp [dyn,orbit]
    linarith only [e,N,H]
  refine ⟨m,J,l,N,?_,D,g,v,l,Q,w,q,z⟩
  rw [U,← chart_size Y b]
  linarith only [mul_le_mul_of_nonneg_left (short_radius s e Y b) (norm_nonneg (dyn c n))]

public theorem chain (N : ℕ) {T : ℝ} (t : 1 ≤ T) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {c x : ℂ} {m n : ℕ} {L R : ℝ} {g : ℂ → ℂ},
      InfiniteReturns c → Expansion.Pullback c x m R g → Carried c g m n →
      0 < n → C*‖dyn c n‖ ≤ 1 → dist (critical n c) c ≤ T*L^2 →
      dist (critical n c) x + C*‖dyn c n‖*L^2 < R →
      ∃ I : Finset ℕ, N < I.card ∧ ∀ j ∈ I, Carried c g m j ∧ 0 < j ∧ j ≤ n ∧
        ‖dyn c j‖ ≤ C*‖dyn c n‖ ∧ dist (critical j c) (critical n c) ≤ C*‖dyn c n‖*L^2 := by
  induction N generalizing T with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro c x m n L R g _ _ W p _ _ _
    refine ⟨{n},by simp,?_⟩
    intro j h
    rw [Finset.mem_singleton.mp h,one_mul,dist_self]
    exact ⟨W,p,le_rfl,le_rfl,by positivity⟩
  | succ N ih =>
    obtain ⟨C,a,H⟩ := ih (show 1 ≤ 2*T by linarith only [t])
    let A := 16*(T+C)
    have h : 16 ≤ A := by unfold A;linarith only [t,a]
    have o : 8*C ≤ A := by unfold A;linarith only [t,a]
    refine ⟨A,by linarith only [h],?_⟩
    intro c x m n L R g s G B p u v f
    have r := (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans u
    obtain ⟨i,b,l,e,w,D,F,z,O⟩ := contact s r
    have q : dist (critical i c) (critical n c) ≤ 8*T*‖dyn c n‖*L^2 := by
      linarith only [w,mul_le_mul_of_nonneg_left v (show 0 ≤ 8*‖dyn c n‖ by positivity)]
    have Y : dist (critical i c) c ≤ 2*T*L^2 := by
      linarith only [q,dist_triangle (critical i c) (critical n c) c,v,
        mul_le_mul_of_nonneg_right r (show 0 ≤ T*L^2 by positivity),
        show 0 ≤ T*L^2 by positivity]
    have P := mul_le_mul_of_nonneg_left e (zero_le_one.trans a)
    have y := mul_le_mul_of_nonneg_right o (norm_nonneg (dyn c n))
    have T₀ : 0 ≤ (T+C)*‖dyn c n‖*L^2 := by positivity
    have V : dist (critical i c) x+C*‖dyn c i‖*L^2 < R := by
      unfold A at f
      linarith only [f,dist_triangle (critical i c) (critical n c) x,q,T₀,
        mul_le_mul_of_nonneg_right P (sq_nonneg L)]
    have X := B.propagate G O (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) V)
    obtain ⟨I,J,K⟩ := H s G X b (by linarith only [u,P,y]) Y V
    have M : n ∉ I := fun j ↦ l.not_ge (K n j).2.2.1
    refine ⟨insert n I,by rw [Finset.card_insert_of_notMem M];omega,?_⟩
    intro j E
    rcases Finset.mem_insert.mp E with rfl|d
    · rw [dist_self]
      exact ⟨B,p,le_rfl,le_mul_of_one_le_left (norm_nonneg _) (by linarith only [h]),by positivity⟩
    obtain ⟨B',r',u',k,w'⟩ := K j d
    refine ⟨B',r',u'.trans l.le,by linarith only [k,P,y],?_⟩
    unfold A
    linarith only [dist_triangle (critical j c) (critical i c) (critical n c),w',q,
      mul_le_mul_of_nonneg_right P (sq_nonneg L),T₀]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
