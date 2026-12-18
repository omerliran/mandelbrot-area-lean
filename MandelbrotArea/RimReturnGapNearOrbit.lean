module

public import MandelbrotArea.RimReturnGapNearBalanced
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
# Closing a balanced orbit near its prescribed terminal point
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

public structure Cycle (c z : ℂ) (q : ℕ) (ε : ℝ) : Prop where
  pos : 0 < q
  returns : (quad c)^[q] z = z
  repels : 1 < ‖mulAt c z q‖
  close : ‖mulAt c z q‖ < 1+ε

public theorem close (η : ℝ) (t : 1 ≤ T) (a : 0 < α) (o : α ≤ 1) (e : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧
      ∀ {c x : ℂ} {i k m : ℕ} {L κ : ℝ}, Base c k L → InfiniteReturns c →
      Balanced c k i m L (T+1) κ d α → dist (critical m c) x ≤ d*L^2 →
      ∃ z : ℂ, Cycle c z (i-m) ε ∧ dist z x < ε*L^2 ∧
        ∀ n, Guided c n k L η → dist (mulAt c z (i-m)) 1 < ε := by
  obtain ⟨θ,b,F⟩ := period (show 1 ≤ T+2 by linarith only [t]) a o (half_pos e)
  obtain ⟨ν,r,j,z,G⟩ := direction (T+1) η a (half_pos e)
  let d := min ν (min θ 1/(8*(T+1)))
  have T₀ := one_pos.trans_le t
  have w : 0 < d := by unfold d;positivity
  have M : d ≤ ν := min_le_left _ _
  have V : d ≤ min θ 1/(8*(T+1)) := min_le_right _ _
  refine ⟨d,w,M.trans j,?_⟩
  intro c x i k m L κ H s Y X
  have P := H.pos
  have D := Y.mono M
  have R := (D.ratio s).1
  have I := Y.stop
  have J := Y.bound
  have U := Y.start
  have W : L^2 ≤ dist (critical m c) c := by
    nth_rw 1 [← Nat.sub_add_cancel U]
    rw [square_distance]
    exact pow_le_pow_left₀ P.le (H.earlier (m-1) (by omega)) _
  have N := Y.move.trans (mul_le_mul (mul_le_mul_of_nonneg_left Y.low (by norm_num : (0:ℝ) ≤ 8))
    Y.point dist_nonneg (by positivity))
  have A : dist (critical m c) (critical i c) ≤ min θ 1*L^2 := N.trans (by
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp V) (sq_nonneg L)])
  have K : dist (critical m c) c ≤ (T+2)*L^2 := by
    have Q := A.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    linarith only [Q,Y.point,dist_triangle (critical m c) (critical i c) c]
  obtain ⟨w,L₀,W₀,X₀,A₀⟩ := F H s (Nat.sub_pos_of_lt I) (by omega) W K Y.inverse
    (by linarith only [R,j]) (A.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
  refine ⟨w,⟨Nat.sub_pos_of_lt I,L₀,A₀,?_⟩,?_,?_⟩
  · rw [dist_eq_norm] at X₀
    linarith only [X₀,z,R,norm_sub_norm_le (mulAt c w (i-m)) (mulAt c (critical m c) (i-m))]
  · linarith only [W₀,X,mul_le_mul_of_nonneg_right (M.trans z) (sq_nonneg L),
      dist_triangle w (critical m c) x]
  intro n g
  linarith only [X₀,(G s g D).1,dist_triangle (mulAt c w (i-m)) (mulAt c (critical m c) (i-m)) 1]

end NearlyNeutral

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
