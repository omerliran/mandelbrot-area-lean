module

public import MandelbrotArea.RimReturnGapPacketCount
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
# Two successive positions at a precritical obstruction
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

namespace Packet
variable {i₀ j₀ : ℕ}

@[expose] public def separation (c : ℂ) (L : ℝ) (i j : ℕ) :=
  max (dist (critical i c) (critical j c))
    (L*dist (critical (i-1) c) (critical (j-1) c))

public lemma first_le : dist (critical i c) (critical j c) ≤ separation c L i j :=
  le_max_left _ _

public lemma second_le : L*dist (critical (i-1) c) (critical (j-1) c) ≤ separation c L i j :=
  le_max_right _ _

public lemma diagonal : separation c L i i = 0 := by simp [separation]

public lemma triangle (p : 0 < L) (c : ℂ) (i j n : ℕ) :
    separation c L i n ≤ separation c L i j + separation c L j n := by
  apply max_le
  · exact (dist_triangle _ (critical j c) _).trans (add_le_add first_le first_le)
  exact (mul_le_mul_of_nonneg_left (dist_triangle _ (critical (j-1) c) _) p.le).trans
    ((mul_add _ _ _).trans_le (add_le_add second_le second_le))

public lemma side (h : Hit c n m R g v) (p : 0 < L) (a : 0 < m)
    (o : L ≤ ‖critical (n-1) c‖) (u : dist (critical m c) (critical n c) < L^2) :
    separation c L m n ≤ dist (critical m c) (critical n c) := by
  let F := (quad c)^[m-1] ∘ g
  have B := Backward.through h.chart a
  change Expansion.Pullback c (critical n c) 1 R F at B
  have b := h.prior
  have J : F 0 = critical (n-1) c := by
    rw [show F 0 = (quad c)^[m-1] (g 0) by rfl,h.base,critical_eq,← iterate_add_apply,
      show m-1+(n-m)=n-1 by omega,← critical_eq]
  have H : F v = critical (m-1) c := by
    rw [show F v = (quad c)^[m-1] (g v) by rfl,h.reaches,← critical_eq]
  let U := closedBall (0:ℂ) ‖v‖
  have V : U ⊆ Renorm.disk := closedBall_subset_ball (mem_ball_zero_iff.mp h.inside)
  have X (w) (l : w ∈ U) : dist (F 0) (F w) ≤ L →
      L*dist (F 0) (F w) ≤ dist (critical m c) (critical n c) := by
    intro d
    have k : L ≤ ‖F 0+F w‖ := by
      have e := norm_add_le (F 0+F w) (F 0-F w)
      rw [show F 0+F w+(F 0-F w)=2*F 0 by ring,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,
        ← dist_eq_norm] at e
      linarith only [e,d,show L ≤ ‖F 0‖ by rwa [J]]
    apply (mul_le_mul_of_nonneg_right k dist_nonneg).trans
    rw [← distance _ _ c,← iterate_one (quad c),B.solves _ origin,B.solves _ (V l),
      mul_zero,add_zero,dist_comm,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg B.pos.le,h.radius]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp l) B.pos.le
  have A : v ∈ U := mem_closedBall_zero_iff.mpr le_rfl
  apply max_le le_rfl
  rw [← J,← H,dist_comm (F v)]
  apply X _ A
  by_contra! e
  obtain ⟨z,w,D⟩ := (convex_closedBall (0:ℂ) ‖v‖).isPreconnected.intermediate_value
    (f:=fun z ↦ dist (F 0) (F z)) (mem_closedBall_self (norm_nonneg v)) A
    (by simp only [dist_eq_norm];exact (continuousOn_const.sub (B.ana.continuousOn.mono V)).norm)
    (show L ∈ Icc (dist (F 0) (F 0)) (dist (F 0) (F v)) by rw [dist_self];exact ⟨p.le,e.le⟩)
  change dist (F 0) (F z) = L at D
  linarith only [u,X _ w D.le,congrArg (fun t : ℝ ↦ L*t) D]

end Packet

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
