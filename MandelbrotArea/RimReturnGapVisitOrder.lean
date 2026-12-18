module

public import MandelbrotArea.RimReturnGapVisitHit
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
# Order and separation of contacts for a common terminal return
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
namespace ContactsAtScale
open Rescaling Rescaling.Span Preimages PhaseTube Envelope Expansion
open FoldScale Chronology ProjectionRate
variable {θ σ μ δ B₀ ρ τ₀ ξ : ℝ} {W X Y Z : ℂ → ℂ}

public lemma Hit.excludes (h : Hit c n i R g v) (l : i < j)
    (H : Expansion.Pullback c a j r F) (e : z ∈ Renorm.disk) (u : w ∈ Renorm.disk)
    (E : g z = (quad c)^[j-i] (F w)) :
    r ≤ dist (critical i c) a := by
  by_contra! b
  have P := Backward.through H l.le
  have V : (quad c)^[i] (g v) ∈ ball a r := by
    rw [h.reaches,← critical_eq];exact mem_ball.mpr b
  obtain ⟨x,k,t,_⟩ := lens_value h.chart P e u E h.inside V
  rw [comp_apply,h.reaches,show j-i = j-(i+1)+1 by omega,iterate_succ_apply',quad,add_eq_right] at t
  exact Backward.omit_origin (Backward.through H l) (Nat.succ_pos _) ⟨x,k,sq_eq_zero_iff.mp t⟩

public lemma Hit.bridge (h : Hit c n i R g v) (u : Hit c n j r F w) (l : i ≤ j) :
    g 0 = (quad c)^[j-i] (F 0) := by
  have k := u.prior
  rw [h.base,u.base,critical_eq,critical_eq,← iterate_add_apply,show j-i+(n-j) = n-i by omega]

public lemma Hit.order (h : Hit c n i R g v) (u : Hit c n j r F w) (l : i < j) :
    r ≤ dist (critical i c) (critical n c) :=
  h.excludes l u.chart origin origin (h.bridge u l.le)

public theorem Hit.separates (h : Hit c n i R g v) (u : Hit c n j r F w)
    (l : i < j) (p : Backward.Inverse c (critical j c) c j d) :
    d ≤ dist (critical i c) (critical j c) := by
  obtain ⟨Y,Q,Z⟩ := p
  have b := u.interior.trans_le ((h.order u l).trans h.interior.le)
  have W := Backward.through u.chart l.le
  have B : (quad c)^[i] (((quad c)^[j-i] ∘ F) w) ∈ ball (critical n c) R := by
    rw [comp_apply,u.reaches,← iterate_add_apply,Nat.add_sub_of_le l.le,← critical_eq]
    exact mem_ball.mpr b
  obtain ⟨x,e,m,_⟩ := lens_value W h.chart origin origin (h.bridge u l.le).symm u.inside B
  apply h.excludes l Q e origin
  rw [m,comp_apply,u.reaches,Z]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
