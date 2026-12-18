module

public import MandelbrotArea.RimReturnGapRotorTrack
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
# A separated model of the short return in derivative coordinates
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

public lemma Balanced.ratio (h : Balanced c k i m L T κ ε α) (s : InfiniteReturns c) :
    ‖mulAt c (critical m c) (i-m)‖ ≤ 1+ε ∧
    1 ≤ (1+ε)*‖mulAt c (critical m c) (i-m)‖ := by
  have P := norm_pos_iff.mpr (s.nonzero m)
  have R := h.upper
  have S := h.lower
  rw [Visits.chain_rule h.stop.le,norm_mul] at R S
  exact ⟨le_of_mul_le_mul_right R P,le_of_mul_le_mul_right (by
    rw [one_mul,mul_assoc];exact S) P⟩

public lemma Balanced.shift (h : Balanced c k i m L T κ ε α)
    (t : 0 < L) (s : InfiniteReturns c) (q : ε ≤ 1) :
    ‖zoom c (critical m c) (i-m) (‖dyn c m‖*L^2) 0‖ ≤ 16*T := by
  have H : (quad c)^[i-m] (critical m c) = critical i c := by
    rw [critical_eq,critical_eq,← iterate_add_apply,Nat.sub_add_cancel h.stop.le]
  have P := norm_pos_iff.mpr (s.nonzero m)
  rw [zoom_zero,H,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity),← dist_eq_norm,dist_comm]
  have Q : ‖dyn c i‖ ≤ 2*‖dyn c m‖ :=
    h.upper.trans (mul_le_mul_of_nonneg_right (by linarith only [q]) P.le)
  linarith only [h.move,mul_le_mul_of_nonneg_right Q
    (dist_nonneg (x:=critical i c) (y:=c)),mul_le_mul_of_nonneg_left h.point P.le]

public theorem Balanced.motion (h : Balanced c k i m L T κ ε α)
    (s : InfiniteReturns c) (H : Guided c n k L η) (q : ε ≤ 1) :
    ∃ z, Motion (zoom c (critical m c) (i-m) (‖dyn c m‖*L^2)) z
      (mulAt c (critical m c) (i-m))
      (16*T) (barrier η) (reach η) α ε := by
  have U := h.stop
  have V := h.bound
  obtain ⟨z,Z,X,W⟩ := mark H s (show m ≤ k by omega)
  let d := ‖dyn c m‖*L^2
  have M := norm_pos_iff.mpr (s.nonzero m)
  have E : 0 < d := by unfold d; have := H.pos; positivity
  have b : d ≤ 2*ε*L^2 := by
    have J : ‖dyn c m‖ ≤ 2*ε := by
      linarith only [h.lower,h.low,mul_le_mul_of_nonneg_right q (norm_nonneg (dyn c i))]
    exact mul_le_mul_of_nonneg_right J (sq_nonneg _)
  have r := h.ratio s
  have l : ‖mulAt c (critical m c) (i-m)‖ ≤ 2 := by linarith only [r.1,q]
  have t : (quad c)^[i-m] (critical m c) = critical i c := by
    rw [critical_eq,critical_eq,← iterate_add_apply,Nat.sub_add_cancel U.le]
  refine ⟨(z-critical m c)/(d:ℂ),?_,
    h.shift H.pos s q,r.1,r.2,fun _ ↦ zoom_error h.inverse t l E b H.pos,
    zoom_separated h.inverse (Nat.sub_pos_of_lt U) l E b H.pos Z W⟩
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg E.le,div_le_iff₀ E,← dist_eq_norm]
  unfold d
  rwa [← mul_assoc]

public theorem direction (T η : ℝ) (r : 0 < α) (u : 0 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ θ ≤ ε ∧
    ∀ {c : ℂ} {n k i m : ℕ} {L κ : ℝ}, InfiniteReturns c →
      Guided c n k L η → Balanced c k i m L T κ θ α →
      dist (mulAt c (critical m c) (i-m)) 1 < ε ∧
      ‖dyn c m‖*L^2 ≤ 2*barrier η*dist (critical i c) (critical m c) := by
  obtain ⟨θ,p,q,v,W⟩ := flat (16*T) (barrier η) (reach η) r u
  refine ⟨θ,p,q,v,?_⟩
  intro c n k i m L κ s H h
  obtain ⟨_,Y⟩ := h.motion s H q
  obtain ⟨J,R⟩ := W Y
  have E : (quad c)^[i-m] (critical m c) = critical i c := by
    rw [critical_eq,critical_eq,← iterate_add_apply,Nat.sub_add_cancel h.stop.le]
  have P := norm_pos_iff.mpr (s.nonzero m)
  have L₀ := H.pos
  rw [zoom_zero,E,norm_div,← dist_eq_norm,Complex.norm_real,Real.norm_of_nonneg
    (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity),one_mul] at R
  exact ⟨J,R⟩

end Rotor

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
