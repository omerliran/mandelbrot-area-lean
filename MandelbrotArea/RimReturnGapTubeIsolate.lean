module

public import MandelbrotArea.RimReturnGapTubeInject
public import MandelbrotArea.RescaleAligned
public import MandelbrotArea.RescaleContactPath
public import MandelbrotArea.RimReturnGapFence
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
# Separation of terminal preimages at any shielded time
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
namespace PhaseTube
open Rescaling Rescaling.Span Rescaling.Growth RootRing Preimages
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public theorem isolated (H : ℝ) (b : 1 ≤ B) (t : 1 ≤ K) :
    ∃ M : ℝ, 0 < M ∧ ∀ {c : ℂ} {n : ℕ} {R r D : ℝ},
      c ∉ attracting → Shielded c n B → 0 < r → Core c R r D H → clear c R n →
      ¬ Rescaling.MarkedPair c n K M R r := by
  obtain ⟨T,η,u,q,r,P⟩ := contact_path H
  obtain ⟨M,v,F⟩ := injective t B (show 1 ≤ T by linarith only [u]) q r
  have a := one_pos.trans_le v
  refine ⟨M,a,?_⟩
  rintro c n R r D s h p g S ⟨d,A,x,y,m,o,e,w,z,l,_,G,j,N⟩
  have X := w x ⟨n,le_rfl,z⟩
  have L := o.trans_le X
  have E := dist_pos.mp L
  have Z : Scale c n (dist x c) K B :=
    ⟨L,t,b,fun _ i ↦ l.trans (mul_le_mul_of_nonneg_left (w _ i) (zero_le_one.trans t)),
      h n le_rfl x z⟩
  have I := F Z s E (P p g S m E (η/2/8) (by positivity))
  apply j (I _ (mem_ball_self (div_pos L a)) (G.trans z.symm))
  rw [mem_ball,lt_div_iff₀' a]
  apply lt_of_le_of_lt _ (N.trans_le X)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right a.le e) dist_nonneg

public theorem shielded_slope (s : c ∉ attracting) (b : 1 ≤ B) (h : Shielded c n B) :
    ‖dyn c (n+1)‖ ≤ 256*scaleCost*B^2 := by
  obtain ⟨x,⟨j,l,z⟩,p,g⟩ :=
    Rescaling.least_zero (Contacts.gap_clear c n) (proximity_pos s n)
  have Y : Scale c n (dist x c) 1 B :=
    ⟨p,le_rfl,b,by simpa only [one_mul] using g,h j l x z⟩
  have R := Y.slope s le_rfl Y.last
  have U := one_pos.trans_le b
  have X : ‖critical n c‖ ≤ B * Real.sqrt (dist x c) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt p.le]
    exact Y.last.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ b (by decide : 2 ≠ 0)) p.le)
  rw [Rescaling.critical_step]
  linarith only [mul_le_mul_of_nonneg_right X (norm_nonneg (dyn c n)),
    mul_le_mul_of_nonneg_left R U.le]

end PhaseTube
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
