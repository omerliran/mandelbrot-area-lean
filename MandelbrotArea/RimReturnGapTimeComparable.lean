module

public import MandelbrotArea.RimReturnGapTimeSpacing
public import MandelbrotArea.LandingBridge
import Mathlib.Analysis.Complex.Polynomial.Basic
import Ray.Schwarz.Mobius
import Ray.Koebe.Koebe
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
# A landing with comparability factor twelve at any return excluding a short prefix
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
namespace TimeGap
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate ContactsAtScale
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

@[expose] public def factor : ℝ := 16*(2*10^60)
@[expose] public def steep (m : ℕ) : ℝ := 1+4096*(m:ℝ)^3

public lemma previous_floor (s : c ∉ attracting) (p : 0 < m)
    (h : ¬Early c n m factor) (u : Previous c i (n+1) (2*size c (n+1))) :
    1 ≤ steep m * ‖dyn c i‖ := by
  rcases i with _|i
  · simp [steep,dyn,orbit]
  have X : ‖critical i c‖ ≤ 2*10^60*‖critical n c‖ := by
    have y := u.start
    rw [size,size,zero_start,zero_start] at y
    linarith only [y]
  have J := fixed_floor s p (T:=2*10^60) h (Nat.le_of_succ_le_succ u.lt.le) X
  unfold steep
  linarith only [J,norm_nonneg (dyn c (i+1))]

public theorem comparable (s : InfiniteReturns c) (b : 1 ≤ B) (p : 0 < m)
    (a : Shielded c n B) (h : ¬Early c n m factor) :
    ∃ q, 0 < q ∧ q ≤ n+1 ∧ ∃ z, ‖z‖ ≤ 6*10^60*‖critical n c‖ ∧
      Slow c z q (24*10^60*(256*scaleCost*B^2*steep m)) 12 := by
  obtain ⟨i,u,_,z,w,X,Y,Z⟩ := Landing.bridge s (Nat.succ_pos n)
  rw [size,zero_start] at w
  refine ⟨_,Nat.sub_pos_of_lt u.lt,Nat.sub_le _ _,z,w,X,Y,Z.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (div_le_iff₀ (norm_pos_iff.mpr (s.nonzero i))).mpr
  have F := previous_floor s.exceptional_mem.2 p h u
  have G := PhaseTube.shielded_slope s.exceptional_mem.2 b a
  have d := one_pos.trans_le scale_one
  linarith only [G,mul_le_mul_of_nonneg_left F
    (show 0 ≤ 256*scaleCost*B^2 by positivity)]

end TimeGap
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
