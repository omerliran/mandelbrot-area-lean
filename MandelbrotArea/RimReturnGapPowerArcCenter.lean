module

public import MandelbrotArea.RimReturnGapPowerContactWide
public import MandelbrotArea.RimReturnGapPowerFlatEarly
public import MandelbrotArea.RescaleClusterFar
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
# An iterate cannot approach the identity on a disk about its critical value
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

namespace Power
variable {u₀ b₁ γ : ℝ}

namespace Arc
open MandelbrotArea.Periods.Surgery.WideFlat
variable {N : ℕ}

public lemma slope (h : AnalyticOnNhd ℂ f univ) (p : 0 < R)
    (a : ∀ z ∈ closedBall x R, ‖f z‖ ≤ K) : ‖deriv f x‖*R ≤ 2*K := by
  have g : MapsTo f (ball x R) (closedBall (f x) (2*K)) := by
    intro w t
    rw [mem_closedBall,dist_eq_norm]
    linarith only [a _ (ball_subset_closedBall t),a _ (mem_closedBall_self p.le),
      norm_sub_le (f w) (f x)]
  exact (le_div_iff₀ p).mp (Complex.norm_deriv_le_div_of_mapsTo_ball
    (h.mono (subset_univ _)).differentiableOn g p)

public theorem center (p : 0 < L) (o : 0 < q)
    (d : ∀ z ∈ closedBall c (L^2), dist ((quad c)^[q] z) z ≤ L^2/4096) : False := by
  let f := fun w ↦ (quad c)^[q] w-w
  have a := slope (f:=f) ((iterate_entire c q).sub analyticOnNhd_id)
    (sq_pos_of_pos p) (K:=L^2/4096) (x:=c)
    (fun z e ↦ by rw [show f z = (quad c)^[q] z-z by rfl,← dist_eq_norm];exact d z e)
  rw [show deriv f c = dyn c q-1 from ((state c c q).2.sub (hasDerivAt_id c)).deriv] at a
  have b : 1/2 ≤ ‖dyn c q‖ := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos p)
    linarith only [a,mul_le_mul_of_nonneg_right (norm_sub_norm_le (1:ℂ) (dyn c q)) (sq_nonneg L),
      congrArg (fun t : ℝ ↦ t*L^2) (norm_sub_rev (1:ℂ) (dyn c q)),
      congrArg (fun t : ℝ ↦ t*L^2) (norm_one (α:=ℂ)),sq_nonneg L]
  have W (z) : dist ((quad c)^[q] z) c = ‖(quad c)^[q-1] z‖^2 := by
    conv_lhs => rw [← Nat.sub_add_cancel o,iterate_succ_apply',quad]
    rw [dist_eq_norm,add_sub_cancel_right,norm_pow]
  have A := slope (iterate_entire c (q-1)) (sq_pos_of_pos p)
    (K:=2*L) (x:=c) (by
      intro z l
      apply le_of_sq_le_sq _ (by positivity)
      rw [← W]
      linarith only [dist_triangle ((quad c)^[q] z) z c,d _ l,mem_closedBall.mp l,sq_nonneg L])
  rw [(state c c (q-1)).2.deriv] at A
  have H : ‖dyn c (q-1)‖*L ≤ 4 := by
    apply le_of_mul_le_mul_right _ p
    change ‖dyn c (q-1)‖*L^2 ≤ 2*(2*L) at A
    linarith only [A]
  have J : ‖critical (q-1) c‖ ≤ L/64 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [critical_eq,← W]
    linarith only [d c (mem_closedBall_self (sq_nonneg L))]
  rw [← Nat.sub_add_cancel o,dyn_succ,norm_mul,norm_mul,Complex.norm_two] at b
  linarith only [b,H,mul_le_mul_of_nonneg_right J (norm_nonneg (dyn c (q-1)))]

end Arc

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
