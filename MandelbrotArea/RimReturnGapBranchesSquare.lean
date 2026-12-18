module

public import MandelbrotArea.RimReturnGapBranchesShort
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
# Retaining an inverse disk under the final squaring step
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

public lemma root_in (A : Expansion.Pullback c (quad c y) 1 R f)
    (b : f 0 = y) (p : 0 < r) (q : r ≤ ‖y‖) (v : R ≤ r*‖y‖) :
    MapsTo f Renorm.disk (ball y r) := by
  intro z w
  by_contra h
  have t := le_of_not_gt (mt mem_ball.mpr h)
  obtain ⟨u,e,E⟩ := (convex_ball (0:ℂ) 1).isPreconnected.intermediate_value
    (f:=fun u ↦ dist (f u) y) origin w
    (by simp only [dist_eq_norm];exact (A.ana.continuousOn.sub continuousOn_const).norm)
    (show r ∈ Icc (dist (f 0) y) (dist (f z) y) by rw [b,dist_self];exact ⟨p.le,t⟩)
  change dist (f u) y = r at E
  have D : ‖y‖ ≤ ‖f u+y‖ := by
    have O := norm_sub_le (f u+y) (f u-y)
    rw [show f u+y-(f u-y)=2*y by ring,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,
      ← dist_eq_norm] at O
    linarith only [O,q,E]
  have H := mem_ball.mp (coord_at A e).1
  rw [iterate_one,distance,E,mul_comm] at H
  exact H.not_ge (v.trans (mul_le_mul_of_nonneg_left D p.le))

public lemma final_step (H : Backward.Inverse c y z m r)
    (p : 0 < R) (q : 0 < r) (w : r ≤ ‖y‖) (d : R ≤ r*‖y‖) :
    Backward.Inverse c (quad c y) z (m+1) R := by
  obtain ⟨g,G,b⟩ := H
  have J (j : ℕ) (l : j < 1) : R ≤ dist (critical j c) (quad c y) := by
    rw [show j=0 by omega,show critical 0 c = c by rfl,dist_comm,quad,dist_eq_norm,
      add_sub_cancel_right,norm_pow,pow_two]
    exact d.trans (mul_le_mul_of_nonneg_right w (norm_nonneg y))
  obtain ⟨f,F,a⟩ := land p (show (quad c)^[1] y = quad c y by rfl) J
  let φ := coord y r ∘ f
  have V (u) (h : u ∈ Renorm.disk) : φ u ∈ Renorm.disk :=
    coord_inside q _ (root_in F a q w d h)
  refine ⟨g ∘ φ,⟨p,?_,?_⟩,?_⟩
  · intro u h
    have A : AnalyticAt ℂ φ u := ((F.ana _ h).sub analyticAt_const).div_const
    exact (G.ana _ (V u h)).comp A
  · intro u h
    rw [iterate_succ_apply',comp_apply,G.solves _ (V _ h),show φ u = (f u-y)/(r:ℂ) by rfl,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr q.ne'),add_sub_cancel]
    exact F.solves _ h
  rw [comp_apply,show φ 0 = 0 by simp [φ,coord,a],b]

end Branches

end Sweep

end RigidReturn
end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
