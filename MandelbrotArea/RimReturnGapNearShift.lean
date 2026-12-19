module

public import MandelbrotArea.RimReturnGapNearContact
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
# Converting a covering at the critical value into a whole progression of center periods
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

namespace NearlyNeutral
variable {N : ℕ}

public lemma returns_zero (j₀ : 0 < j) (w : U ⊆ V)
    (e : V ⊆ ((quad c)^[j]) '' U) (d : c ∈ V) (a : 0 < m) :
    ∃ z ∈ U, (quad c)^[m*j-1] z = 0 := by
  obtain ⟨z,y,Q⟩ := repeat_cover w e a d
  rw [← Nat.sub_add_cancel (Nat.mul_pos a j₀),iterate_succ_apply',quad,add_eq_right] at Q
  exact ⟨z,y,sq_eq_zero_iff.mp Q⟩

/-- The time shift can be repeated with no dependence of the tolerance
on the number of repetitions. Only a clearing up to the total shift in
the parameter disk is needed. -/
public theorem shift (e : 0 < δ) (w : 0 < β) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ {c x : ℂ} {j i m : ℕ} {r : ℝ} {V : Set ℂ},
      0 < r → 0 < j → β*r ≤ ‖critical i c‖ →
      c ∈ V → ball (critical (i+1) c) (α*r^2) ⊆ V →
      V ⊆ ((quad c)^[j]) '' ball (critical (i+1) c) (α*r^2) →
      0 < m → 0 < dist x c → critical i x = 0 →
      clear c ((1+δ)*dist x c) (m*j) →
        ∃ y ∈ ball c ((1+δ)*dist x c), critical (i+m*j) y = 0 := by
  let L := 2/δ
  let A := Surgery.Younger.size L ^ 2
  have b : 0 < A := pow_pos (one_pos.trans_le (Surgery.Younger.size_one L)) _
  let α := min 1 (β^2/(A+1))
  have p : 0 < α := by unfold α;positivity
  have u : (A+1)*α ≤ β^2 := (le_div_iff₀' (by positivity)).mp (min_le_right _ _)
  refine ⟨α,p,min_le_left _ _,?_⟩
  intro c x j i m r V R J U d Y g o a T W
  have S : Punctures.Core c ((1+δ)*dist x c) (dist x c) (δ*dist x c) L :=
    ⟨mul_pos e a,by linarith,by unfold L;field_simp;exact le_rfl⟩
  obtain ⟨z,Z,E⟩ := returns_zero J Y g d o
  have l : A*dist z (critical (i+1) c) < dist z c := by
    have v := pow_le_pow_left₀ (mul_pos w R).le U 2
    rw [mul_pow,← square_distance] at v
    linarith only [v,dist_triangle_left (critical (i+1) c) c z,
      dist_comm z (critical (i+1) c),dist_comm z c,mul_le_mul_of_nonneg_right u (sq_nonneg r),
      mul_lt_mul_of_pos_left (mem_ball.mp Z) (show 0 < A+1 by positivity)]
  have A₀ : m*j-1+1=m*j := Nat.sub_add_cancel (Nat.mul_pos o J)
  have F := contact S (mem_closedBall.mpr (le_refl (dist x c))) T (j:=m*j-1)
    (by rwa [A₀]) E l
  rwa [A₀] at F

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
