module

public import MandelbrotArea.RimReturnGapPowerDiaCubic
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
# Lifting through an interior endpoint until a contact is reached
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

namespace Diameter
open Contact
variable {N : ℕ}

public lemma advance (d : 0 < δ) (h : Window c x n m R δ g) (l : m < n)
    (v : c ∉ g '' Renorm.disk) : ∃ G, Window c x n (m+1) R δ G := by
  let u := coord x R (critical n c)
  have a : u ∈ Renorm.disk :=
    coord_inside h.chart.pos _ (mem_ball.mpr (by linarith only [h.endpt,mul_pos d h.chart.pos]))
  have y : AnalyticOnNhd ℂ (fun w ↦ g w-c) Renorm.disk :=
    fun w k ↦ (h.chart.ana w k).sub analyticAt_const
  have o (w) (k : w ∈ Renorm.disk) : g w-c ≠ 0 :=
    fun p ↦ v ⟨w,k,sub_eq_zero.mp p⟩
  obtain ⟨f,b,_,e⟩ := y.exists_root o (n:=2) (by decide)
  have s (w) (k : w ∈ Renorm.disk) : quad c (f w) = g w := by
    rw [quad,← e _ k,sub_add_cancel]
  have z : (f u)^2 = (critical (n-(m+1)) c)^2 := by
    apply add_right_cancel (b:=c)
    change quad c (f u) = quad c (critical (n-(m+1)) c)
    rw [s _ a,show g u = _ from h.base,critical_eq,critical_eq,
      show n-m = n-(m+1)+1 by omega,iterate_succ_apply']
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp z with r|r
  · refine ⟨f,⟨h.chart.pos,b,?_⟩,h.zero,h.endpt,r⟩
    intro w k
    rw [iterate_succ_apply,s w k,h.chart.solves _ k]
  refine ⟨fun w ↦ -f w,⟨h.chart.pos,fun w k ↦ (b w k).neg,?_⟩,h.zero,h.endpt,?_⟩
  · intro w k
    rw [iterate_succ_apply,show quad c (-f w) = quad c (f w) by simp [quad],
      s w k,h.chart.solves _ k]
  exact neg_eq_iff_eq_neg.mpr r

public theorem first (d : 0 < δ) (p : 0 < R) (a : ‖x‖ ≤ (1-δ)*R)
    (b : dist (critical n c) x ≤ (1-δ)*R) (l : m ≤ n)
    (h : ¬∃ g, Window c x n m R δ g) :
    ∃ j < m, ∃ g, Window c x n j R δ g ∧ c ∈ g '' Renorm.disk := by
  induction m with
  | zero =>
    apply False.elim
    refine h ⟨fun t ↦ x+(R:ℂ)*t,⟨p,fun _ _ ↦ analyticAt_const.add
      (analyticAt_const.mul analyticAt_id),fun _ _ ↦ rfl⟩,a,b,?_⟩
    rw [coord,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),add_sub_cancel,Nat.sub_zero]
  | succ m ih =>
    by_cases v : ∃ g, Window c x n m R δ g
    · obtain ⟨g,H⟩ := v
      exact ⟨m,Nat.lt_succ_self _,g,H,by_contra fun w ↦ h (advance d H l w)⟩
    obtain ⟨j,r,T⟩ := ih (by omega) v
    exact ⟨j,Nat.lt_succ_of_lt r,T⟩

end Diameter

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
