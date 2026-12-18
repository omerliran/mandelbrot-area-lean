module

public import MandelbrotArea.RimReturnGapDebitRapid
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
# A univalent terminal chart at every intermediate point of the orbit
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
namespace ProjectionRate
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma move (t : Strip c n i R g) (h : i ≤ l) (p : l ≤ n) :
    ∃ F, Strip c n l R F ∧ Chronology.terminal c n l F = Chronology.terminal c n i g := by
  let F := (quad c)^[l-i] ∘ g
  have E : Chronology.terminal c n l F = Chronology.terminal c n i g := by
    ext z
    rw [Chronology.terminal,Chronology.terminal,comp_apply,
      show F z = (quad c)^[l-i] (g z) from rfl,← iterate_add_apply,
      show n-l+(l-i) = n-i by omega, comp_apply]
  have W : InjOn (Chronology.terminal c n l F) Renorm.disk := E.symm ▸ t.simple
  refine ⟨F,⟨⟨p,?_,?_,?_,?_⟩,W⟩,E⟩
  · exact fun _ e ↦ (iterate_entire c _ _ (mem_univ _)).comp (t.ana _ e)
  · exact fun _ a _ b v ↦ W a b (congrArg ((quad c)^[n-l]) v)
  · unfold F
    rw [comp_apply,t.base,critical_eq,← iterate_add_apply,Nat.sub_add_cancel h,critical_eq]
  intro z u
  change ‖Chronology.terminal c n l F z‖ < R
  rw [E];exact t.maps _ u

public lemma quarter (t : Strip c n l R g) (p : l < n)
    (q : ‖z‖ < 1/4) : ‖g z‖ ≤ 3*‖critical l c‖ := by
  have D : ‖deriv g 0‖ ≤ 4*‖critical l c‖ := by
    by_contra! u
    have H : 0 ∈ ball (g 0) (‖deriv g 0‖/4) := by
      rw [mem_ball,dist_zero_left,t.base]
      linarith only [u]
    obtain ⟨v,e,y⟩ := koebe_quarter t.ana t.inj H
    exact t.avoids e (by omega : 0 < n-l) y
  have m : ‖z‖ < 1 := by linarith only [q]
  have G := Univalent.growth t.ana t.inj m
  rw [t.base,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr m))] at G
  have Y : 1/2 ≤ (1-‖z‖)^2 := by nlinarith only [q]
  linarith only [mul_le_mul_of_nonneg_left Y (norm_nonneg (g z-critical l c)),
    G,mul_le_mul_of_nonneg_left q.le (norm_nonneg (deriv g 0)),D,
    norm_sub_norm_le (g z) (critical l c)]

end ProjectionRate
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
