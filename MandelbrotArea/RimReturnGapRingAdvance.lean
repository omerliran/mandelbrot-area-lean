module

public import MandelbrotArea.RimReturnGapRingLift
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
# Forward propagation of a precritical omission along the actual orbit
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
namespace RootRing
open Rescaling Rescaling.Span
variable {θ σ μ δ B₀ : ℝ} {W X Y Z : ℂ → ℂ}

/-- A precritical annulus centered on 0 at the scale of the i-th critical image. -/
@[expose] public def Radial (c : ℂ) (k i : ℕ) (K : ℝ) :=
  ∀ {m : ℕ} {z : ℂ}, m < k-i → (quad c)^[m] z = 0 →
    K*‖critical i c‖ < ‖z‖ ∨ K*‖z‖ < ‖critical i c‖

public lemma Radial.weaken (h : Radial c k i K) (l : A ≤ K) : Radial c k i A := by
  intro m z v e
  rcases h v e with t|t
  · exact .inl ((mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans_lt t)
  exact .inr ((mul_le_mul_of_nonneg_right l (norm_nonneg _)).trans_lt t)

public lemma Radial.square (h : Radial c k i K) (p : 0 < K) :
    GapAt c (k-i-1) (K^2) (sqsize c c i) := by
  intro m l z e
  obtain ⟨y,rfl⟩ := Ramified.root c z
  have t : dist (quad c y) c = ‖y‖^2 := by
    rw [dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  rw [t,sqsize,← critical_eq,← mul_pow,← mul_pow]
  rcases h (m:=m+1) (z:=y) (by omega) (by rwa [iterate_succ_apply]) with u|u
  · exact .inr ((sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr u)
  exact .inl ((sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr u)

public theorem GapAt.advance (v : GapAt c (k-i-1) (128*K) (sqsize c c i))
    (h : Rescaling.Branch c n q (128*K) (sqsize c c i)) (s : NoShort c n)
    (g : i+1+q = j) (t : 1 ≤ K) : Radial c k j K := by
  intro m z l e
  by_contra! u
  obtain ⟨x,w,r,y⟩ := lift h s rfl g t u.2 u.1
  have f : (quad c)^[m+q] x = 0 := by rwa [iterate_add_apply,w]
  exact (v _ (by omega) _ f).elim r.not_gt y.not_gt

/-- After one step the new annulus at the next critical value has the
square of the previous width, up to an absolute constant. -/
public theorem Radial.advance (v : Radial c k i B)
    (h : Rescaling.Branch c n q (128*K) (sqsize c c i)) (s : NoShort c n)
    (g : i+1+q = j) (t : 1 ≤ K) (p : 0 < B) (u : 128*K ≤ B^2) :
    Radial c k j K :=
  ((v.square p).weaken h.positive u).advance h s g t

end RootRing
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
