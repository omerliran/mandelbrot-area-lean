module

public import MandelbrotArea.SurgeryBlocksFence
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.AbsMax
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
# A uniform lower bound on every shifted value up to a fixed number of blocks
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Blocks

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open SingleDeep
open Ramified.Landing.FullPull

variable {J : ℕ} {Y T : ℝ}

public lemma Charge.terminal (h₀ : Charge q ε)
    (f : First c J r) (e : Fence c z m r) (b : n < m) (h : n < (q+1)*(J+1))
    (u : Before c z J n r) (x : 0 < dist z c) (t : η ≤ 1)
    (a : ∀ y, Earlier c m y → η*dist z c ≤ dist z y) :
    η*(ε*r/16) ≤ ‖(quad c)^[n] z‖ := by
  by_contra! w
  have d := mul_pos h₀.pos f.pos
  have g := w.trans_le (mul_le_of_le_one_left (by positivity) t)
  have U₀ := h₀.free f e b h u (by linarith only [d,g])
    (by linarith only : 16*(ε*r/16) ≤ ε*r)
  obtain ⟨y,l,j⟩ := U₀.zero (by positivity) rfl g
  rw [dist_comm y z] at j
  linarith only [j,mul_lt_mul_of_pos_right w x,
    mul_le_mul_of_nonneg_left (a y ⟨n,b,l⟩) (by positivity : 0 ≤ ε*r/16)]

public theorem terminal (v : 0 < η) (t : η ≤ 1) (q : ℕ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ {c z : ℂ} {J m n : ℕ} {r : ℝ},
      First c J r → Fence c z m r → n < m → n < q*(J+1) → 0 < dist z c →
      (∀ y, Earlier c m y → η*dist z c ≤ dist z y) →
      α*r ≤ ‖(quad c)^[n] z‖ := by
  induction q with
  | zero =>
    refine ⟨1,one_pos,le_rfl,?_⟩
    intro c z J m n r f e b q
    simp at q
  | succ q ih =>
    obtain ⟨α,p,l,D⟩ := ih
    obtain ⟨ε,k⟩ := charge q
    have g := k.pos
    refine ⟨η*(ε*α/16),by positivity,?_,?_⟩
    · apply (mul_le_of_le_one_left (by positivity : 0 ≤ ε*α/16) t).trans
      linarith only [mul_le_of_le_one_right g.le l,k.small]
    intro c z J m n r f e b h x a
    have o := mul_le_of_le_one_left f.pos.le l
    have Q : Before c z J n (α*r) := by
      intro i s
      rw [Nat.add_mul,one_mul] at h
      exact D f e (by omega) (by omega) x a
    have F : Fence c z m (α*r) := fun i y u l j ↦ e i y u l (j.trans o)
    have r₀ := k.terminal (f.mono (mul_pos p f.pos) o) F b h Q x t a
    exact (le_of_eq (by ring : η*(ε*α/16)*r = η*(ε*(α*r)/16))).trans r₀

end Blocks

end
end MandelbrotArea.Periods.Surgery
