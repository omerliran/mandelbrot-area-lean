module

public import MandelbrotArea.SurgeryBlocksOuter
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
# An inductive lifting estimate near a small terminal value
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

@[expose] public def Visit (q : ℕ) (ε : ℝ) : Prop :=
  ∀ {c z : ℂ} {J n : ℕ} {r R : ℝ}, First c J r → n < q*(J+1) → Before c z J n r →
    ‖(quad c)^[n] z‖ ≤ ε*r → 0 < R → R ≤ ε*r → Outer c z n R

public lemma Last.shorter (h₀ : Last c i ℓ k r)
    (u : First c J r) (b : i < (q+1)*(J+1)) (e : ℓ ≠ 0) :
    k < q*(J+1) := by
  rw [Nat.add_mul,one_mul] at b
  have := h₀.time
  have := u.before h₀.close e
  omega

public lemma Last.sibling (h₀ : Last c i ℓ k r) (f : First c J r)
    (v : Visit q δ) (b : i < (q+1)*(J+1)) (t : ε ≤ 1/8) (a : 4*ε ≤ δ)
    (p : ‖critical i c‖ ≤ 2*ε*r) (o : 0 < R) (w : R ≤ ε*r) :
    Backward.Inverse c (critical i c) (critical ℓ c) k R := by
  have t' := mul_le_mul_of_nonneg_right t f.pos.le
  rcases eq_or_ne ℓ 0 with l|l
  · have x := h₀.origin (by linarith only [t',p]) l o (by linarith only [w,t',f.pos])
    rw [l,show critical 0 c = c from rfl,show k=i by have := h₀.time;omega]
    exact x
  have d := mul_le_mul_of_nonneg_right a f.pos.le
  have e := v (z:=critical ℓ c) f.half (h₀.shorter f b l)
    (fun _ k ↦ h₀.other _ (by omega)) (by rw [h₀.end_eq];linarith only [p,d])
    o (by linarith only [w,d,o])
  have y := e.inverse o
  rwa [h₀.end_eq] at y

public lemma Meet.first (k : Meet c z n i R φ) (U₀ : Last c i ℓ j r)
    (v : Visit q δ) (t : ε ≤ 1/8) (a : 4*ε ≤ δ) (g : 1028*price*ε < 1)
    (f : First c J r) (h : n < (q+1)*(J+1)) (b : Before c z J n r)
    (p : ‖(quad c)^[n] z‖ ≤ ε*r) (w : R ≤ ε*r) :
    i = n ∧ j = n ∧ ℓ = 0 ∧ ‖critical i c‖ ≤ r/4 ∧
      dist z c * ‖dyn c i‖ ≤ 514*R := by
  have d := k.depth
  have y := k.sheet.pos
  have o := U₀.time
  have m := dist_triangle (critical i c) ((quad c)^[n] z) 0
  rw [dist_zero_right,dist_zero_right] at m
  have l : ‖critical i c‖ ≤ 2*ε*r := by linarith only [k.target,m,p,w]
  have u : ‖critical i c‖ ≤ r/4 := by
    linarith only [l,mul_le_mul_of_nonneg_right t f.pos.le]
  have D := U₀.sibling f v (d.trans_lt h) t a l y w
  by_cases e : j = n
  · have x : ℓ = 0 := by omega
    have W := k.compare U₀ D
    refine ⟨by omega,e,x,u,?_⟩
    rw [show j=i by omega,show n-i=0 by omega,iterate_zero_apply,x,
      show critical 0 c = c from rfl] at W
    exact W
  have z := k.far U₀ f.pos D (b.far f.pos (U₀.full f u) (by omega))
  linarith only [mul_le_mul_of_nonneg_left z price_pos.le,
    mul_le_mul_of_nonneg_right (U₀.slope f u) f.pos.le,
    mul_le_mul_of_nonneg_left w price_pos.le,mul_lt_mul_of_pos_right g f.pos]

public lemma Visit.next (v : Visit q δ) (t : ε ≤ 1/8)
    (a : 4*ε ≤ δ) (g : 1028*price*ε < 1) : Visit (q+1) ε := by
  intro c z J n r R f h b p y w i G k
  obtain ⟨ℓ,j,U₀⟩ := last c i r
  exact (k.first U₀ v t a g f h b p w).1

public theorem visit (q : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ Visit q ε := by
  induction q with
  | zero =>
    refine ⟨1/8,by norm_num,le_rfl,?_⟩
    intro c z J n r R h k
    simp at k
  | succ q ih =>
    obtain ⟨δ,d,b,u⟩ := ih
    let ε := min (δ/4) (1/(2048*price))
    have x := price_pos
    have p : 0 < ε := lt_min (by positivity) (by positivity)
    have o : 4*ε ≤ δ := by linarith only [show ε ≤ δ/4 from min_le_left _ _]
    have t : ε ≤ 1/8 := by linarith only [o,b]
    refine ⟨ε,p,t,u.next t o ?_⟩
    have w := (le_div_iff₀ (by positivity : 0 < 2048*price)).mp
      (show ε ≤ 1/(2048*price) from min_le_right _ _)
    linarith only [w]

end Blocks

end
end MandelbrotArea.Periods.Surgery
