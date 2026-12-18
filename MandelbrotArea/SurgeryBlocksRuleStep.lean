module

public import MandelbrotArea.SurgeryBlocksRule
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
# End slope control passes through one more possible visit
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

namespace Rule
variable (h₀ : Rule q ε)
include h₀

public lemma segment (e : 0 < ε) (l : ε ≤ 1) (f : First c J r)
    (h : i < (q+1)*(J+1)) (a : 0 < M) (b : ∀ j ≤ i, M ≤ ‖dyn c j‖)
    (p : 0 < R) (u : R ≤ ε/10^8*r^2*M)
    (y : Last c i ℓ k r) :
    Backward.Inverse c (critical i c) (critical ℓ c) k R ∧
      ε*M ≤ 4096*‖mulAt c (critical ℓ c) k‖ := by
  have D := mul_pos (sq_pos_of_pos f.pos) a
  have U := y.time
  rcases eq_or_ne ℓ 0 with j|j
  · have z : Cascade.Wide c i R := by
      apply Cascade.wide p a (d:=(r/2)^2) _ b
      · exact fun _ v ↦ pow_le_pow_left₀ (half_pos f.pos).le (y.first j _ v) _
      linarith only [u,D,mul_le_of_le_one_left D.le l]
    rw [j,show critical 0 c = c from rfl,show k=i by omega]
    refine ⟨Cascade.family p z i le_rfl,?_⟩
    change ε*M ≤ 4096*‖dyn c i‖
    linarith only [mul_le_of_le_one_left a.le l,b i le_rfl,a]
  have o : 0 < dist (critical ℓ c) c := by
    obtain ⟨ℓ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero j
    exact Cascade.positive f.outside _
  have d := y.shorter f h j
  have Q : ∀ j ≤ k, M ≤ ‖dyn c j‖ := fun j t ↦ b j (by omega)
  have w : R ≤ ε*(r/2)^2*M := by linarith only [u,mul_pos e D]
  have H := h₀.lift f.half d a Q y.other p w
  rw [y.end_eq] at H
  exact ⟨H,h₀.lower e l f.half d a Q y.other o y.close⟩

public lemma step (e : 0 < ε) (l : ε ≤ 1) : Rule (q+1) (ε/10^8) := by
  intro c z J n r M R f h a b t u i g G
  have d := G.depth
  obtain ⟨ℓ,k,y⟩ := last c i r
  have U := y.time
  obtain ⟨H,o⟩ := h₀.segment e l f (d.trans_lt h) a (fun _ v ↦ b _ (v.trans d)) G.sheet.pos u y
  by_cases w : k = n
  · have v := G.compare y H
    rw [w,Nat.sub_self,iterate_zero_apply,show ℓ=0 by omega,show critical 0 c=c from rfl] at v
    exact ⟨by omega,(mul_le_mul_of_nonneg_left (b n le_rfl) dist_nonneg).trans v⟩
  have m : r^2 ≤ dist ((quad c)^[n-k] z) c := by
    rw [show n-k=n-k-1+1 by omega,iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
    exact pow_le_pow_left₀ f.pos.le (t _ (by omega)) _
  have y' := G.far y f.pos H m
  linarith only [u,y',G.sheet.pos,mul_le_mul_of_nonneg_right o (sq_nonneg r)]

end Rule

public theorem rule (q : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ Rule q ε := by
  induction q with
  | zero =>
    refine ⟨1,one_pos,le_rfl,?_⟩
    intro c z J n r M R f h
    simp at h
  | succ q ih =>
    obtain ⟨ε,e,l,h⟩ := ih
    exact ⟨ε/10^8,by positivity,by linarith only [l],h.step e l⟩

end Blocks

end
end MandelbrotArea.Periods.Surgery
