module

public import MandelbrotArea.CuspSeparation
public import MandelbrotArea.PrecriticalBranch
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Cutting along one backward orbit
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Visits.Punctures.Preimages Univalent.Punctured
namespace Clearance

/-- The distance test concerns a single orbit ending at zero. -/
public structure Flight (c x : ℂ) (n : ℕ) (R ρ ε : ℝ) : Prop where
  pos : 0 < R
  rad : 0 < ρ
  small : ε ≤ 1/2
  bound : 10^120 * R^2 ≤ ε * ρ
  outside : Outside c n ε
  endAt : (quad c)^[n] x = 0
  far : ∀ j < n, ρ ≤ ‖(quad c)^[j] x‖^2

namespace Flight

variable (h : Flight c x n R ρ ε)
include h

public lemma inward : (1024*R)^2 < ρ/10^103 := by
  linarith only [h.bound,h.rad,mul_le_mul_of_nonneg_right h.small h.rad.le]

public lemma tail (l : i < n) : ClearValue c i ((quad c)^[n-i] x) ρ := by
  intro j a
  obtain ⟨m,e⟩ := Nat.exists_eq_succ_of_ne_zero (show j+(n-i) ≠ 0 by omega)
  rw [← iterate_add_apply,e,iterate_succ_apply',dist_eq_norm,quad,add_sub_cancel_right,norm_pow]
  exact h.far _ (by omega)

public lemma shallow (l : i < n) (u : Chart c R i f g)
    (e : g 0 = (quad c)^[n-i] x) (m : v ∈ disk) (y : g v = c) :
    1-‖v‖ ≤ (1/10^25)^2 := by
  by_contra! b
  have a : ClearValue c i (g 0) ρ := e.symm ▸ h.tail l
  have d : ρ ≤ dist (g 0) c := a 0 (Nat.zero_le _)
  have k := caught_at u m y b d
  have p := h.pos
  obtain ⟨H,r,z,t,j⟩ := Visits.trap_chart_bound (Nat.succ_pos i) (by positivity)
    h.inward k.into (fun _ r _ t ↦ k.periodic_at a h.rad h.inward h.bound r (Nat.succ_pos _) t)
  exact h.outside H (r.trans l) z t j

public theorem along (k : x ∈ S) : Along c R n S := by
  intro i l f g v u _ s m y
  obtain ⟨z,d,a⟩ := s (mem_image_of_mem ((quad c)^[n-i]) k)
  have b : z = 0 := by
    apply u.target.inj d Charts.center_mem
    rw [← u.solves _ d,a,← iterate_add_apply,Nat.add_sub_of_le l.le,h.endAt,u.base]
  subst z
  refine ⟨?_,h.shallow l u a m y⟩
  intro j b
  rw [a,← iterate_add_apply]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  exact (show (1024*R)^2 ≤ ρ by linarith only [h.inward,h.rad]).trans (h.far _ (by omega))

end Flight

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
