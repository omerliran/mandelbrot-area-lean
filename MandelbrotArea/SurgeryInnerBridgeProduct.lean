module

public import MandelbrotArea.SurgeryInnerBridgeSuffix
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# A weighted product at every intermediate point in the corridor
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace InnerBridge

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {I₀ : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open ShiftBridge
open Ramified.Landing.FullPull

variable {J : ℕ} {T H : ℝ} {Y Z F G Q W : ℂ → ℂ}
open Complex (exp)
open Punctures.Contacts

namespace Site
variable (h₀ : Site c x z n K d M)
include h₀

omit h₀ in
public lemma chain (c x : ℂ) (i j : ℕ) :
    ‖deriv ((quad c)^[i+j+1]) x‖ =
      ‖deriv ((quad c)^[i]) ((quad c)^[j+1] x)‖ *
        (2*‖(quad c)^[j] x‖*‖deriv ((quad c)^[j]) x‖) := by
  have p := (state c ((quad c)^[j+1] x) i).2.comp x (state c x (j+1)).2
  rw [Nat.add_assoc,iterate_add,p.deriv,
    (state c ((quad c)^[j+1] x) i).2.deriv,(state c x j).2.deriv]
  change ‖mulAt c ((quad c)^[j+1] x) i * mulAt c x (j+1)‖ =
    ‖mulAt c ((quad c)^[j+1] x) i‖ * (2*‖(quad c)^[j] x‖*‖mulAt c x j‖)
  have e : point c x j = (quad c)^[j] x := rfl
  rw [mulAt_step,e,norm_mul,norm_mul,norm_mul,Complex.norm_two]

public theorem product (v : i+j+1 = n) :
    d*M ≤ 10^8*K^2*‖(quad c)^[j] z‖^2*‖dyn c i‖ := by
  by_contra! h
  obtain ⟨a,b,e⟩ := h₀.blocked v h
  have t := h₀.base
  rw [← v,chain] at t
  have u := one_pos.trans_le h₀.large
  have k := mul_le_mul (mul_le_mul e a (norm_nonneg _) (by positivity))
    b (by have := h₀.pos; positivity) (by positivity)
  have j' := mul_le_mul_of_nonneg_right (le_self_pow₀ h₀.large (by decide : 2 ≠ 0))
    (by positivity : 0 ≤ ‖(quad c)^[j] z‖^2*‖dyn c i‖)
  linarith only [mul_le_mul_of_nonneg_left t h₀.pos.le,k,j',h,mul_pos h₀.pos h₀.slope]

end Site

end InnerBridge

end
end MandelbrotArea.Periods.Surgery
