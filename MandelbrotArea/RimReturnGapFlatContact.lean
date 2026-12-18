module

public import MandelbrotArea.RimReturnGapFlatScene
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
# A uniform bound on moving preimages that meet the diagonal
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

public structure Close (c : ℂ) (k : ℕ) (R r : ℝ) (Y : ℂ → ℂ) : Prop where
  near : ∃ z ∈ closedBall c r, ∃ j < k, ∃ Z, Pull c R j Z ∧ dist (Z z) z ≤ 8*dist (Y z) z

@[expose] public def separationCost (A B : ℝ) :=
  Punctures.cost B (Punctures.cost B (8*A)) * Punctures.cost B 9

public lemma separationCost_one (t : 1 ≤ A) : 1 ≤ separationCost A B :=
  one_le_mul_of_one_le_of_one_le (cost_one (cost_one (by linarith only [t]) _) _)
    (cost_one (by norm_num) _)

public theorem Scene.contact (s : Scene c n k L η A R Y) (w : Close c k R r Y)
    (H : Core c R r D B) (p : a ∈ closedBall c r) (h : Pull c R k X)
    (e : X a = a) (m : x ∈ closedBall c r) :
    dist (X x) (Y x) ≤ separationCost A B * dist x (Y x) := by
  obtain ⟨z,q,j,l,Z,g,v⟩ := w.near
  have t : 1 ≤ 8*A := by linarith only [s.pos]
  have F (u) (b : u ∈ ball c R) : X u ≠ Y u := by
    intro a₀
    exact SignCross.diagonal_free s.apart (H.inside p)
      (((agreement s.free b le_rfl le_rfl h s.pull a₀).2 (H.inside p)).symm.trans e)
  have J : dist (Z x) (Y x) ≤ Punctures.cost B 9 * dist x (Y x) := by
    have U := carry (f:=fun u ↦ Z u-Y u) (g:=fun u ↦ u-Y u) H q m (by norm_num : (1:ℝ) ≤ 9)
      (g.ana.fun_sub s.pull.ana) (analyticOnNhd_id.fun_sub s.pull.ana)
      (fun _ y ↦ sub_ne_zero.mpr (s.separate l g y))
      (fun _ y ↦ sub_ne_zero.mpr (SignCross.diagonal_free s.apart y).symm)
      (fun _ y E ↦ g.ne s.free l _ y (sub_left_inj.mp E))
    rw [dist_eq_norm,dist_eq_norm]
    apply U.upper
    rw [← dist_eq_norm,← dist_eq_norm]
    rw [dist_comm (Y z)] at v
    linarith only [v,dist_triangle (Z z) z (Y z)]
  have M := carry (f:=fun u ↦ X u-Y u) (g:=fun u ↦ Z u-Y u)
    H p m (cost_one t B) (h.ana.fun_sub s.pull.ana) (g.ana.fun_sub s.pull.ana)
    (fun _ y ↦ sub_ne_zero.mpr (F _ y))
    (fun _ y ↦ sub_ne_zero.mpr (s.separate l g y))
    (fun _ y E ↦ l.ne (agreement s.free y l.le le_rfl g h (sub_left_inj.mp E).symm).1)
  have U := M.upper (by rw [e,← dist_eq_norm,← dist_eq_norm];exact s.relative l g H p)
  rw [← dist_eq_norm,← dist_eq_norm] at U
  rw [separationCost,mul_assoc]
  exact U.trans (mul_le_mul_of_nonneg_left J
    (zero_le_one.trans (cost_one (cost_one t B) _)))

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
