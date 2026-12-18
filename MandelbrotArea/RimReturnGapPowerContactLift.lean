module

public import MandelbrotArea.RimReturnGapPowerContactCount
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
# Matching the positions before and after the last squaring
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

public structure Lift (c : ℂ) (n m : ℕ) (g G : ℂ → ℂ) (r : ℝ) : Prop where
  chart : Expansion.Pullback c (critical (n+1) c) (m+1) r G
  start : G 0 = critical (n-m) c
  carries : ∀ {i : ℕ}, Carried c G (m+1) i →
    Site c g m (i-1) ∧ ‖critical (i-1) c‖ ≤ 2*‖critical n c‖ ∧
      ‖critical n c‖ ≤ 2*‖critical (i-1) c‖

public theorem lift (s : InfiniteReturns c) (h : Protected c n m R δ g)
    (p : 0 < α) (o : 2*α ≤ 1) (w : 2*α*‖critical n c‖ ≤ R) :
    ∃ G, Lift c n m g G (α*‖critical n c‖^2) := by
  let y := critical n c
  let r := α*‖y‖^2
  have e : 0 < ‖y‖ := norm_pos_iff.mpr (s.no_center _)
  have a : 0 < r := by unfold r; positivity
  have q : α*‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left e.le (by linarith only [o])
  have d : r ≤ α*‖y‖*‖y‖ := by unfold r;rw [sq,mul_assoc]
  have J (j : ℕ) (l : j < 1) : r ≤ dist (critical j c) (quad c y) := by
    rw [show j=0 by omega,show critical 0 c = c by rfl,dist_comm,quad,dist_eq_norm,
      add_sub_cancel_right,norm_pow,pow_two]
    exact d.trans (mul_le_mul_of_nonneg_right q e.le)
  obtain ⟨f,F,b⟩ := land a (show (quad c)^[1] y = quad c y by rfl) J
  let φ := coord y R ∘ f
  have P := h.chart.pos
  have U (u) (k : u ∈ Renorm.disk) : dist (f u) y < α*‖y‖ :=
    mem_ball.mp (root_in F b (mul_pos p e) q d k)
  have V (u) (k : u ∈ Renorm.disk) : ‖φ u‖ ≤ 1/2 := by
    rw [show φ u = (f u-y)/(R:ℂ) by rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg P.le,
      ← dist_eq_norm,div_le_iff₀ P]
    change 2*α*‖y‖ ≤ R at w
    linarith only [U u k,w]
  have A (u) (k : u ∈ Renorm.disk) : φ u ∈ Renorm.disk :=
    mem_ball_zero_iff.mpr (by linarith only [V u k])
  have B (u) (k : u ∈ Renorm.disk) : (quad c)^[m] ((g ∘ φ) u) = f u := by
    rw [comp_apply,h.chart.solves _ (A u k),show φ u = (f u-y)/(R:ℂ) by rfl,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr P.ne')]
    exact add_sub_cancel _ _
  refine ⟨g ∘ φ,⟨a,?_,?_⟩,?_,?_⟩
  · intro u k
    have Y : AnalyticAt ℂ φ u := ((F.ana _ k).sub analyticAt_const).div_const
    exact (h.chart.ana _ (A u k)).comp Y
  · intro u k
    rw [iterate_succ_apply',B _ k,critical_eq,iterate_succ_apply',← critical_eq]
    exact F.solves u k
  · rw [comp_apply,show φ 0 = 0 by simp [φ,coord,b],h.base]
  rintro i ⟨l,u,k,t⟩
  have z : f u = critical (i-1) c := by
    rw [← B u k,t,critical_eq,← iterate_add_apply,show m+(i-(m+1))=i-1 by omega,← critical_eq]
  refine ⟨⟨by omega,φ u,V u k,?_⟩,?_⟩
  · rw [show i-1-m=i-(m+1) by omega]
    exact t
  have D := U u k
  have Q := abs_norm_sub_norm_le (f u) y
  rw [← dist_eq_norm] at Q
  rw [← z]
  change ‖f u‖ ≤ 2*‖y‖ ∧ ‖y‖ ≤ 2*‖f u‖
  constructor <;> linarith only [(abs_le.mp Q).1,(abs_le.mp Q).2,D,
    mul_le_mul_of_nonneg_right o e.le,e]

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
