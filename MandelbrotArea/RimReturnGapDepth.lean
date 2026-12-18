module

public import MandelbrotArea.RimReturnGapPairs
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
# The critical return at a first obstruction has a two-sided derivative estimate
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

public lemma cross_slope (s : NoShort c n) (l : m ≤ n)
    (Y : Expansion.Pullback c (critical n c) n d f) (z : f 0 = c)
    (H : Expansion.Pullback c (critical m c) m B G) (q : G 0 = c)
    (U : u ∈ disk) (F : ‖u‖ = 1-η) (X : x ∈ disk) (M : ‖x‖ = 1/4096)
    (P : G x = (quad c)^[n-m] (f u)) (N : ‖dyn c m‖ ≤ 8*‖dyn c n‖) :
    η^3 ≤ 256 * ‖dyn c (n-m)‖ := by
  have I := (pull_carry (Backward.through Y l) U).2
  rw [comp_apply,comp_apply,z,← P,F,sub_sub_cancel,← critical_eq] at I
  have J := (pull_carry H X).1
  rw [q,M] at J
  change (1-1/4096)*‖mulAt c (G x) m‖ ≤ 8*‖dyn c m‖ at J
  have E : ‖dyn c n‖ = ‖mulAt c (critical (n-m) c) m‖ * ‖dyn c (n-m)‖ := by
    have t := NeutralCycle.weight_add c c m (n-m)
    rw [show m+(n-m)=n by omega] at t
    rw [critical_eq,← norm_mul]
    exact congrArg norm t
  have W : η^3 * ‖mulAt c (critical (n-m) c) m‖ ≤ 256*‖dyn c n‖ := by
    linarith only [I,J,N,norm_nonneg (dyn c m)]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr s.nonzero)
  have T := mul_le_mul_of_nonneg_right W (norm_nonneg (dyn c (n-m)))
  nth_rw 1 [E]
  linarith only [T]

public lemma width_lower (Y : Expansion.Pullback c y n d f) (z : f 0 = c)
    (i : k < n) (L₀ : L^2 ≤ ‖deriv f 0‖) (p : 0 < L)
    (h : ‖critical k c‖ ≤ T*L) :
    ‖dyn c (k+1)‖ ≤ 4*T^2 := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
  have J := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at J
  linarith only [prefix_width Y z i,J,
    mul_le_mul_of_nonneg_left L₀ (norm_nonneg (dyn c (k+1)))]

public lemma root_distance (Y : Expansion.Pullback c y n d f) (z : f 0 = c)
    (i : k < n) (m : (quad c)^[k] a = 0) :
    ‖deriv f 0‖ ≤ 4*dist a c := by
  have H := Backward.through Y (Nat.sub_le n k)
  rw [show n-(n-k)=k by omega] at H
  have V : a ∉ f '' disk := by
    rintro ⟨v,p,rfl⟩
    exact Backward.omit_origin H (Nat.sub_pos_of_lt i)
      ⟨v,p,by rw [comp_apply,m]⟩
  have U := (show Sheet f from ⟨Y.ana,Y.inj⟩).quarter V
  rwa [z,dist_comm] at U

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
