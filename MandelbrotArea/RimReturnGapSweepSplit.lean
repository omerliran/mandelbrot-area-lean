module

public import MandelbrotArea.RimReturnGapSweepCarry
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
# A single strong prefix and the reflected derivative at every comparable visit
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

public structure Split (c : ℂ) (n m i : ℕ) (T δ : ℝ) : Prop where
  time : i+1 = n-m
  prior : m < n
  early : ‖critical m c‖ ≤ T*‖critical n c‖
  strong : δ ≤ ‖dyn c (m+1)‖
  late : ‖critical i c‖ ≤ T*‖critical n c‖
  lower : δ*‖dyn c (n+1)‖ ≤ ‖dyn c (i+1)‖
  upper : δ*‖dyn c (i+1)‖ ≤ ‖dyn c (n+1)‖

public theorem split (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T δ : ℝ, 1 ≤ T ∧ 0 < δ ∧
      ∀ {c : ℂ} {n j : ℕ}, InfiniteReturns c → Shielded c n B →
        j < n → ‖critical j c‖ ≤ C*‖critical n c‖ →
        ∃ m ≤ j, ∃ i, Split c n m i T δ := by
  obtain ⟨L,ε,t,p,F⟩ := deep b a
  obtain ⟨α,o,_,H⟩ := base b
  have D₀ := one_pos.trans_le Span.scale_one
  let M := 128*(B*scaleCost)*B*(L+1)^2
  let T := max (L+1) (32*L/ε^2)
  let δ := min (min (α*ε/(32*L)) (ε^3/(4*M))) (ε^2/(256*L))
  have M₀ : 0 < M := by unfold M;positivity
  have d : 0 < δ := by unfold δ;positivity
  have x : L+1 ≤ T := le_max_left _ _
  have y : 32*L ≤ T*ε^2 := (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have d₁ : δ*(32*L) ≤ α*ε :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _))
  have d₂ : δ*(4*M) ≤ ε^3 :=
    (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
  have d₃ : δ*(256*L) ≤ ε^2 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨T,δ,by linarith only [x,t],d,?_⟩
  intro c n j S h l u
  have s := S.exceptional_mem.2
  obtain ⟨R,V,W,_,E⟩ := F S h
  obtain ⟨m,k,g,v,A,O⟩ := E j l u
  have z := norm_pos_iff.mpr (S.no_center n)
  let i := n-m-1
  have w := A.prior
  have I : i+1 = n-m := by unfold i;omega
  have P : ‖critical n c‖ ≤ R := by linarith only [V,z]
  have Z : ‖critical m c‖ ≤ (L+1)*‖critical n c‖ := by
    have G := dist_triangle (critical m c) (critical n c) 0
    rw [dist_zero_right,dist_zero_right] at G
    linarith only [A.interior,W,G]
  have J : ‖critical n c‖*‖dyn c m‖ ≤ M := by
    have G := pow_le_pow_left₀ (norm_nonneg _) Z 2
    rw [mul_pow] at G
    have U := (PhaseHull.standard s b h).slope s w.le G
    rwa [Real.sqrt_sq z.le] at U
  obtain ⟨Q,N⟩ := transfer s A I P p O
  refine ⟨m,k,i,I,w,Z.trans (mul_le_mul_of_nonneg_right x z.le),?_,?_,?_,?_⟩
  · rw [Rescaling.critical_step]
    apply le_of_mul_le_mul_left _ (one_pos.trans_le t)
    linarith only [d₁,mul_le_mul_of_nonneg_left (depth_floor s A P p O) o.le,
      mul_le_mul_of_nonneg_right ((H s h).earlier m w.le) (show 0 ≤ L*‖dyn c m‖ by positivity),
      mul_le_mul_of_nonneg_right W (show 0 ≤ α*‖dyn c m‖ by positivity),
      mul_nonneg z.le (norm_nonneg (dyn c m))]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos p)
    linarith only [N,W,mul_le_mul_of_nonneg_right y z.le]
  · rw [Rescaling.critical_step]
    have K := mul_le_mul_of_nonneg_left (carry A I p O).2 z.le
    apply le_of_mul_le_mul_left _ M₀
    linarith only [K,mul_le_mul_of_nonneg_right J (norm_nonneg (dyn c (i+1))),
      mul_le_mul_of_nonneg_right d₂ (show 0 ≤ ‖critical n c‖*‖dyn c n‖ by positivity)]
  rw [Rescaling.critical_step c n]
  apply le_of_mul_le_mul_left _ (one_pos.trans_le t)
  linarith only [Q,mul_le_mul_of_nonneg_right W (norm_nonneg (dyn c n)),
    mul_le_mul_of_nonneg_right d₃ (norm_nonneg (dyn c (i+1)))]

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
