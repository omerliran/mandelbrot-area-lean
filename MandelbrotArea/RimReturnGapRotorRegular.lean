module

public import MandelbrotArea.RimReturnGapRotorInverse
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
# A regular inverse on a nearby returning orbit controls the derivative from below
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

namespace Rotor
variable {θ ν μ : ℝ}

public theorem inverse_ratio (s : NoShort c i)
    (h : Backward.Inverse c (critical i c) (critical m c) (i-m) R)
    (l : m < i) (p : 0 < β) (q : β ≤ 1)
    (w : dist (critical m c) (critical i c) ≤ β^2*R) :
    ‖dyn c m‖ ≤ (1+β)^3 * ‖dyn c i‖ := by
  obtain ⟨g,H,y⟩ := h
  have X := radius_le (s _ (Nat.sub_le _ _)) H p q
  have E := H.slope origin
  rw [y] at X E
  have J : β*R*‖dyn c m‖ ≤
      (1+β)^2 * (dist (critical m c) (critical i c) + β*R) * ‖dyn c i‖ := by
    rw [Visits.chain_rule l.le,norm_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right X (norm_nonneg _))
    rw [mul_assoc,mul_comm ‖deriv g 0‖,E]
  apply le_of_mul_le_mul_left _ (mul_pos p H.pos)
  linarith only [J,mul_le_mul_of_nonneg_right w
    (mul_nonneg (sq_nonneg (1+β)) (norm_nonneg (dyn c i)))]

public lemma Drop.label (f : Drop c i m ε) (h : Guided c n k L η) (s : InfiniteReturns c)
    (a : i ≤ k+1) (b : 16*‖dyn c i‖ ≤ 1)
    (u : dist (critical i c) c ≤ T*L^2)
    (p : 0 < κ) (q : 32768*κ ≤ 1) (v : 1024*κ*T ≤ 1) :
    Label c k L κ (i-m) := by
  have j := f.short
  obtain ⟨B,z,t⟩ := f.toStableDrop.guided (no_short s _) b u h.pos
    (fun _ l ↦ h.earlier _ (by omega)) p q v
  exact ⟨by omega,by omega,i,B,z,t⟩

/-- The return starts at a noninitial point P_m of the critical
orbit and ends at P_i. It has a genuine shorter guided period i−m. -/
public structure Balanced (c : ℂ) (k i m : ℕ) (L T κ ε α : ℝ) : Prop where
  start : 0 < m
  stop : m < i
  bound : i ≤ k+1
  label : Label c k L κ (i-m)
  point : dist (critical i c) c ≤ T*L^2
  low : ‖dyn c i‖ ≤ ε
  move : dist (critical m c) (critical i c) ≤ 8*‖dyn c i‖*dist (critical i c) c
  upper : ‖dyn c i‖ ≤ (1+ε)*‖dyn c m‖
  lower : ‖dyn c m‖ ≤ (1+ε)*‖dyn c i‖
  inverse : Backward.Inverse c (critical i c) (critical m c) (i-m) (α*L^2)

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
