module

public import MandelbrotArea.SurgeryBlocksRuleStep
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
# Uniform derivative and injectivity across an arbitrary fixed number of blocks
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

public lemma Rule.control (h₀ : Rule q ε) (e : 0 < ε)
    (f : First c J r) (h : m < q*(J+1)) (a : 0 < A) (b : Low c A (p+m))
    (x : 0 < dist (critical p c) c) (t : ∀ i < m, r ≤ ‖(quad c)^[i] (critical p c)‖) :
    Control c p m A (ε*r^2) := by
  let M := ‖dyn c (p+m)‖/A
  have v : 0 < M := div_pos (norm_pos_iff.mpr (no_short_of_out f.outside (p+m)).nonzero) a
  have u : ∀ i ≤ m, M ≤ ‖dyn c i‖ :=
    fun i y ↦ (div_le_iff₀ a).mpr (by rw [mul_comm];exact b i (by omega))
  let d := min (ε*r^2) (dist (critical p c) c)
  have z : 0 < ε*r^2 := mul_pos e (sq_pos_of_pos f.pos)
  have y : 0 < d := lt_min z x
  have w : d/8192*M/1024 ≤ ε*r^2*M := by
    linarith only [mul_le_mul_of_nonneg_right (show d ≤ ε*r^2 from min_le_left _ _) v.le,
      mul_pos y v]
  have j : 514*(d/8192*M/1024) < dist (critical p c) c*M := by
    linarith only [mul_le_mul_of_nonneg_right
      (show d ≤ dist (critical p c) c from min_le_right _ _) v.le,mul_pos y v]
  have l := (from_free f.outside a y (h₀.free f h v u t w j)).slope
  rw [min_eq_left (show d ≤ dist (critical p c) c from min_le_right _ _)] at l
  refine ⟨l,Cascade.image_disk ?_ (h₀.lift f h v u t (by positivity : 0 < ε*r^2/8192*M/1024)
    (by linarith only [mul_pos z v]))⟩
  unfold M
  rw [add_comm p,dyn_add,norm_mul]
  exact le_of_eq (by ring)

public theorem control (v : 0 < η) (t : η ≤ 1) (q : ℕ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧ ∀ {c : ℂ} {J m p : ℕ} {r A : ℝ},
      First c J r → m < q*(J+1) → Fence c (critical p c) m r → 0 < A →
      Low c A (p+m) → 0 < dist (critical p c) c →
      (∀ y, Earlier c m y → η*dist (critical p c) c ≤ dist (critical p c) y) →
      Control c p m A (β*r^2) := by
  obtain ⟨ε,e,l,h⟩ := rule q
  obtain ⟨α,p,u,g⟩ := terminal v t q
  refine ⟨ε*α^2,by positivity,(mul_le_of_le_one_left (sq_nonneg _) l).trans (pow_le_one₀ p.le u),?_⟩
  intro c J m n r A f b y a d x z
  rw [mul_assoc,← mul_pow]
  exact h.control e (f.mono (mul_pos p f.pos) (mul_le_of_le_one_left f.pos.le u)) b a d x
    (fun _ i ↦ g f y i (i.trans b) x z)

end Blocks

end
end MandelbrotArea.Periods.Surgery
