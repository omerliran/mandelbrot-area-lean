module

public import MandelbrotArea.RimReturnGapRigidCluster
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
# Keeping both radial bounds along the search for a short return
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

public theorem descend (s : NoShort c n) (a : 16*‖dyn c n‖ ≤ 1) :
    ∃ i ≤ n, ‖dyn c i‖ ≤ ‖dyn c n‖ ∧
      dist (critical i c) (critical n c) ≤ 128*‖dyn c n‖*dist (critical n c) c ∧
      ∃ m, Drop c i m 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m,_,l,_,w,k⟩ := short_step s a
    rcases le_total ‖dyn c n‖ (2*‖dyn c m‖) with b|b
    · exact ⟨n,le_rfl,le_rfl,by rw [dist_self]; positivity,
        m,k b,by simpa [one_add_one_eq_two] using b,w⟩
    have H : ‖dyn c m‖ ≤ ‖dyn c n‖ := by linarith only [b,norm_nonneg (dyn c n)]
    obtain ⟨i,t,u,v,Q⟩ := ih m l (s.weaken l.le) (by linarith only [H,a])
    have Y : dist (critical m c) c ≤ (3/2)*dist (critical n c) c := by
      linarith only [dist_triangle (critical m c) (critical n c) c,w,
        mul_le_mul_of_nonneg_right a (dist_nonneg (x:=critical n c) (y:=c))]
    refine ⟨i,t.trans l.le,u.trans H,?_,Q⟩
    linarith only [dist_triangle (critical i c) (critical m c) (critical n c),v,w,
      mul_le_mul_of_nonneg_left Y (norm_nonneg (dyn c m)),
      mul_le_mul_of_nonneg_right b (dist_nonneg (x:=critical n c) (y:=c)),
      show 0 ≤ ‖dyn c n‖*dist (critical n c) c by positivity]

public lemma move_radius (h : |dist x c-ξ| ≤ d*L^2) (e : dist y x ≤ α*L^2)
    (v : d+α ≤ θ) : |dist y c-ξ| ≤ θ*L^2 := by
  obtain ⟨a,b⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor <;> linarith only [a,b,e,dist_triangle y x c,
    dist_triangle_left x c y,mul_le_mul_of_nonneg_right v (sq_nonneg L)]

public lemma drop_at_radius (s : InfiniteReturns c) (p : 1 ≤ T) (a : 16*θ ≤ 1)
    (b : θ*(1+136*(T+1)) ≤ ε) (v : ε ≤ 1)
    (h : AtRadius c j L ξ θ) (u : ξ ≤ T*L^2) :
    ∃ i ≤ j, AtRadius c i L ξ ε ∧ ‖dyn c i‖ ≤ θ ∧
      ∃ m, Drop c i m 1 ∧ dist (critical m c) (critical i c) ≤ ε*L^2 ∧
        |dist (critical m c) c-ξ| ≤ ε*L^2 := by
  obtain ⟨i,l,o,d,m,D⟩ := descend (no_short s j) (by linarith only [h.1,a])
  have f := (norm_nonneg _).trans h.1
  have w := zero_le_one.trans p
  have y : θ+128*θ*(T+1)+8*θ*(T+1) ≤ ε := by linarith only [b]
  have z : θ+128*θ*(T+1) ≤ ε := by
    linarith only [y,show 0 ≤ θ*(T+1) by positivity]
  have t : θ ≤ ε := by linarith only [z,show 0 ≤ θ*(T+1) by positivity]
  have X : dist (critical j c) c ≤ (T+1)*L^2 := by
    linarith only [u,(abs_le.mp h.2).2,mul_le_mul_of_nonneg_right (t.trans v) (sq_nonneg L)]
  have V : dist (critical i c) (critical j c) ≤ (128*θ*(T+1))*L^2 := by
    rw [mul_assoc (128*θ)]
    exact d.trans (mul_le_mul (by gcongr;exact h.1) X dist_nonneg (by positivity))
  have M := move_radius h.2 V le_rfl
  have A : dist (critical i c) c ≤ (T+1)*L^2 := by
    linarith only [u,(abs_le.mp M).2,mul_le_mul_of_nonneg_right (z.trans v) (sq_nonneg L)]
  have O := o.trans h.1
  have Y : dist (critical m c) (critical i c) ≤ (8*θ*(T+1))*L^2 := by
    rw [mul_assoc (8*θ)]
    exact D.move.trans (mul_le_mul (by gcongr) A dist_nonneg (by positivity))
  refine ⟨i,l,⟨O.trans t,move_radius h.2 V z⟩,O,m,D,Y.trans ?_,move_radius M Y y⟩
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg L)
  linarith only [y,f,show 0 ≤ θ*(T+1) by positivity]

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
