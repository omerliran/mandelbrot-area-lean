module

public import MandelbrotArea.CuspSlope
public import MandelbrotArea.CubicIsolation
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
# Critical separation from a bound on small multipliers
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

open Visits Schottky

/-- Exclude only parameters deep in the multiplier coordinate. -/
@[expose] public def Outside (c : ℂ) (n : ℕ) (ε : ℝ) :=
  ∀ H : ↑components, period H ≤ n → ∀ w, ‖w‖ ≤ ε → Dirichlet.g H w ≠ c

public lemma Scale.rim (s : Scale c n R ρ ε) (w : Outside c n ε) : Shallow c R n := by
  intro i l f g v h m e
  by_contra! b
  have u := caught h m e b l s.hole
  have p := s.pos
  obtain ⟨H,a,z,d,k⟩ := trap_chart_bound (Nat.succ_pos i) (by positivity) s.inward
    u.into (fun _ r _ t ↦ u.periodic s l r (Nat.succ_pos _) t)
  exact w H (a.trans l) z d k

public lemma Scale.avoid (s : Scale c n R ρ ε) (w : Outside c n ε) :
    ∀ i < n, R ≤ ‖critical i c‖ :=
  fun _ l ↦ avoids_zero s.pos s.spacing (s.rim w) l

public lemma exterior (v : c ∉ attracting) (w : clear x r n) (p : 0 < r)
    (b : 0 ≤ L) (l : dist c x ≤ L*r) : Outside x n (1/(32*(L+1))) := by
  rintro H m z k rfl
  have d := disk_increment v H (k.trans ((div_le_iff₀ (by positivity)).mpr (by linarith)))
  let y := Dirichlet.g H z
  let a := (central H).val
  have e : r ≤ dist y a := by
    by_contra! j
    rw [dist_comm] at j
    exact w _ (mem_ball.mpr j) _ (by have := period_pos H; omega) (central_hit H).hit
  have t : dist c a ≤ (L+1) * dist y a := by
    linarith only [l,mul_le_mul_of_nonneg_left e b,dist_triangle c y a]
  rw [le_div_iff₀ (by positivity)] at k
  linarith only [d,p,e,mul_le_mul_of_nonneg_right t (norm_nonneg z),
    mul_le_mul_of_nonneg_right k (dist_nonneg (x:=y) (y:=a))]

/-- A parameter with a short return either has a nearby earlier preimage
of zero, or has a short attracting cycle with a small multiplier. -/
public theorem earlier (u : Outside c n ε) (p : 0 < ε) (m : ε ≤ 1/2) (l : i < n) :
    ∃ y, Earlier c n y ∧ ε * dist y c ≤ 10^121 * ‖critical i c‖^2 := by
  by_cases z : critical i c = 0
  · exact ⟨c,⟨i,l,(critical_eq i c).symm.trans z⟩,by simp [z]⟩
  have a := norm_pos_iff.mpr z
  by_contra! t
  let ρ := 10^121 * ‖critical i c‖^2 / ε
  have s : Scale c n (2*‖critical i c‖) ρ ε := by
    refine ⟨by positivity,by unfold ρ; positivity,m,?_,fun y j ↦ ?_⟩
    · unfold ρ
      rw [mul_div_cancel₀ _ p.ne']
      linarith only [sq_nonneg ‖critical i c‖]
    exact (div_le_iff₀ p).mpr (by rw [mul_comm _ ε]; exact (t y j).le)
  linarith only [a,s.avoid u _ l]

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
