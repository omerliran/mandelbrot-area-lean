module

public import MandelbrotArea.RimReturnGapVisitPull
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
# Contacts on inverse disks with a common terminal center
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

public structure Hit (c : ℂ) (n m : ℕ) (R : ℝ) (g : ℂ → ℂ) (v : ℂ) : Prop where
  prior : m < n
  chart : Expansion.Pullback c (critical n c) m R g
  base : g 0 = critical (n-m) c
  inside : v ∈ Renorm.disk
  reaches : g v = c

public lemma first (p : 0 < R) (l : m ≤ n)
    (h : ¬Backward.Inverse c (critical n c) (critical (n-m) c) m R) :
    ∃ i < m, ∃ g v, Hit c n i R g v := by
  induction m with
  | zero => exact (h (by rw [Nat.sub_zero];exact Backward.trivial_inverse _ p)).elim
  | succ m ih =>
    by_cases w : Backward.Inverse c (critical n c) (critical (n-m) c) m R
    · obtain ⟨g,U,V⟩ := w
      have A : c ∈ g '' Renorm.disk := by
        by_contra t
        apply h
        apply Backward.advance U _ t
        rw [V,critical_eq,critical_eq,show n-m = n-(m+1)+1 by omega,iterate_succ_apply']
      obtain ⟨v,e,y⟩ := A
      exact ⟨m,Nat.lt_succ_self _,g,v,⟨by omega,U,V,e,y⟩⟩
    obtain ⟨i,b,z⟩ := ih (by omega) w
    exact ⟨i,Nat.lt_succ_of_lt b,z⟩

public lemma Hit.radius (h : Hit c n m R g v) :
    dist (critical m c) (critical n c) = R * ‖v‖ :=
  stop_distance h.chart h.inside h.reaches

public lemma Hit.interior (h : Hit c n m R g v) :
    dist (critical m c) (critical n c) < R := by
  rw [h.radius]; exact mul_lt_of_lt_one_right h.chart.pos (mem_ball_zero_iff.mp h.inside)

public theorem located (b : 1 ≤ B) (a : 1 ≤ C) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ {c : ℂ} {n j : ℕ} {R : ℝ}, c ∉ attracting → Shielded c n B →
      j < n → ‖critical j c‖ ≤ C*‖critical n c‖ → T*‖critical n c‖ < R →
      ∃ m ≤ j, ∃ g v, Hit c n m R g v := by
  obtain ⟨T,t,H⟩ := disk_bound b a
  refine ⟨T,t,?_⟩
  intro c n j R s h l z d
  have p := (mul_nonneg (zero_le_one.trans t) (norm_nonneg _)).trans_lt d
  suffices A : ∃ m < j+1, ∃ g v, Hit c n m R g v by simpa only [Nat.lt_succ_iff] using A
  apply first p (by omega : j+1 ≤ n)
  intro w
  apply d.not_ge
  apply H s h (i:=n-(j+1)) (by omega) z
  rwa [Nat.sub_sub_self (by omega : j+1 ≤ n)]

end ContactsAtScale
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
