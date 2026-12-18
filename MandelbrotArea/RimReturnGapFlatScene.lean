module

public import MandelbrotArea.RimReturnGapFlatOpposite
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
# Separating the marked preimage from all earlier preimages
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

public structure Scene (c : ℂ) (n k : ℕ) (L η A R : ℝ) (Y : ℂ → ℂ) : Prop where
  pos : 1 ≤ A
  guided : Guided c n k L η
  mark : SignCross.Mark c (Y c) k L A
  free : clear c R k
  pull : Pull c R k Y
  apart : Coupled.Apart c R 0 Y

namespace Scene
variable (s : Scene c n k L η A R Y)
include s

public lemma spacing (l : j < k) (e : (quad c)^[j] z = 0) (v : Y c ≠ z) :
    dist c (Y c) ≤ 8*A*dist z (Y c) := by
  have p := s.guided.pos
  have J := s.mark.along 0 (Nat.zero_le _)
  rw [Nat.sub_zero,iterate_zero_apply,critical_eq,iterate_zero_apply] at J
  have K := s.guided.spacing (Nat.le_succ k) s.mark.root (l.trans s.guided.short).le e v
  rw [dist_comm,dist_comm z]
  apply le_of_mul_le_mul_left _ p
  linarith only [mul_le_mul_of_nonneg_right J (dist_nonneg (x:=Y c) (y:=z)),
    mul_le_mul_of_nonneg_right K (dist_nonneg (x:=Y c) (y:=c))]

public lemma separate (l : j < k) (g : Pull c R j Z) (p : x ∈ ball c R) :
    Z x ≠ Y x := fun e ↦ l.ne (agreement s.free p l.le le_rfl g s.pull e).1

public lemma relative (l : j < k) (g : Pull c R j Z) (H : Core c R r D B)
    (p : a ∈ closedBall c r) :
    dist a (Y a) ≤ Punctures.cost B (8*A)*dist (Z a) (Y a) := by
  have t : 1 ≤ 8*A := by linarith only [s.pos]
  have o := mem_closedBall_self (x:=c) (dist_nonneg.trans (mem_closedBall.mp p))
  have S := carry (f:=fun x ↦ x-Y x) (g:=fun x ↦ Z x-Y x) H o p t
    (analyticOnNhd_id.fun_sub s.pull.ana) (g.ana.fun_sub s.pull.ana)
    (fun _ m ↦ sub_ne_zero.mpr (SignCross.diagonal_free s.apart m).symm)
    (fun _ m ↦ sub_ne_zero.mpr (s.separate l g m))
    (fun _ m e ↦ g.ne s.free l _ m (sub_left_inj.mp e).symm)
  rw [dist_eq_norm,dist_eq_norm]
  apply S.upper
  rw [← dist_eq_norm,← dist_eq_norm]
  exact s.spacing l (g.ends _ (H.inside o)) (s.separate l g (H.inside o)).symm

end Scene

end PhaseFlat
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
