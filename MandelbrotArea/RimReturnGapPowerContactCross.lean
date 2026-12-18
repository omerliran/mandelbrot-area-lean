module

public import MandelbrotArea.RimReturnGapPowerContactCompact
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
# A branch reaching the critical value cannot contain its own shifted pullback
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

namespace Contact
variable {N : ℕ} {l₁ : ℕ}

public theorem reject (h : Hit c n m R g v) (w : 0 < l) (q : l ≤ m)
    (p : 0 < η) (o : η ≤ 1) (t : ‖v‖ < η)
    (f : MapsTo ((quad c)^[m-l] ∘ g) (ball 0 η) (ball (critical n c) R))
    (a : z ∈ ball 0 η) (b : u ∈ Renorm.disk)
    (y : (quad c)^[m-l] (g z) = (quad c)^[m] (g u))
    (e : g z = (quad c)^[l] (g u)) : False := by
  let H := (quad c)^[m-l] ∘ g
  have D : Expansion.Pullback c (critical n c) l R H := Backward.through h.chart q
  let F := fun x : ℂ ↦ (η:ℂ)*x
  let J := coord (critical n c) R ∘ (H ∘ F)
  have A (x) (s : x ∈ Renorm.disk) : F x ∈ ball (0:ℂ) η := by
    rw [mem_ball_zero_iff]
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact mul_lt_of_lt_one_right p (mem_ball_zero_iff.mp s)
  have W (x) (s : x ∈ Renorm.disk) : J x ∈ Renorm.disk := coord_inside D.pos _ (f (A x s))
  have b₀ : 0 < R := D.pos
  have G : Expansion.Pullback c (critical n c) (m+l) (R*η) (g ∘ J) := by
    refine ⟨mul_pos b₀ p,?_,?_⟩
    · intro x s
      have U : AnalyticAt ℂ F x := analyticAt_const.mul analyticAt_id
      have E := (D.ana _ (ball_subset_ball o (A _ s))).comp U
      have B : AnalyticAt ℂ J x := (E.sub analyticAt_const).div_const
      exact (h.chart.ana _ (W x s)).comp B
    intro x s
    rw [Nat.add_comm,iterate_add_apply,comp_apply,h.chart.solves _ (W _ s)]
    rw [show J x = (H (F x)-critical n c)/(R:ℂ) by rfl,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr b₀.ne'),add_sub_cancel,
      D.solves _ (ball_subset_ball o (A x s)),Complex.ofReal_mul,mul_assoc]
  have B : z/(η:ℂ) ∈ Renorm.disk := by
    rw [Renorm.disk,mem_ball_zero_iff,norm_div,Complex.norm_real,Real.norm_of_nonneg p.le]
    exact (div_lt_one p).mpr (mem_ball_zero_iff.mp a)
  have I : J (z/(η:ℂ)) = u := by
    rw [show J (z/(η:ℂ)) = coord (critical n c) R
      ((quad c)^[m-l] (g ((η:ℂ)*(z/(η:ℂ))))) by rfl,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr p.ne'),y,(coord_at h.chart b).2]
  have r := h.excludes (Nat.lt_add_of_pos_right w) G (ball_subset_ball o a) B
    (by rw [comp_apply,I,show m+l-m=l by omega];exact e)
  rw [h.radius] at r
  exact (mul_lt_mul_of_pos_left t b₀).not_ge r

end Contact

end Power

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
