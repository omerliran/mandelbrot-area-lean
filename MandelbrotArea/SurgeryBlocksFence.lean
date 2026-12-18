module

public import MandelbrotArea.SurgeryBlocksVisit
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
# Initial derivative control across smaller scales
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

@[expose] public def Fence (c z : ℂ) (m : ℕ) (r : ℝ) :=
  ∀ n < m, ∀ u : ℝ, 0 < u → u ≤ r → Simple c n (n+1) u →
    u ≤ 64*dist z c * ‖dyn c n‖

public lemma fence (b : r^2 ≤ dist z c) : Fence c z m r := by
  intro n _ u t f G
  have d : ‖critical n c‖*u ≤ dist z c := by
    linarith only [mul_le_mul_of_nonneg_right G.deep t.le,pow_le_pow_left₀ t.le f 2,b]
  linarith only [mul_le_mul_of_nonneg_right G.floor t.le,
    mul_le_mul_of_nonneg_right d (norm_nonneg (dyn c n))]

public structure Charge (q : ℕ) (ε : ℝ) : Prop where
  pos : 0 < ε
  small : ε ≤ 1/10^8
  cost : 1028*price*ε < 1
  past : ∃ δ, 4*ε ≤ δ ∧ Visit q δ

public theorem charge (q : ℕ) : ∃ ε, Charge q ε := by
  obtain ⟨δ,d,_,h⟩ := visit q
  let ε := min (min (δ/4) (1/10^8)) (1/(2048*price))
  have x := price_pos
  have p : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have m : ε ≤ min (δ/4) (1/10^8) := min_le_left _ _
  refine ⟨ε,p,m.trans (min_le_right _ _),?_,δ,
    by linarith only [m.trans (min_le_left _ _)],h⟩
  have w := (le_div_iff₀ (by positivity : 0 < 2048*price)).mp
    (show ε ≤ 1/(2048*price) from min_le_right _ _)
  linarith only [w]

public theorem Charge.free (h₀ : Charge q ε)
    (f : First c J r) (e : Fence c z m r) (b : n < m) (h : n < (q+1)*(J+1))
    (u : Before c z J n r) (p : ‖(quad c)^[n] z‖ ≤ ε*r) (w : R ≤ ε*r) :
    Free c z n R := by
  intro i l g G o v
  have T : Meet c z n i R g := ⟨l,G,o,v⟩
  obtain ⟨ℓ,j,U₀⟩ := last c i r
  obtain ⟨δ,a,V⟩ := h₀.past
  obtain ⟨y,_,s,_,d⟩ := T.first U₀ V (by linarith only [h₀.small]) a h₀.cost f h u p w
  have A := dist_triangle (critical i c) ((quad c)^[n] z) 0
  rw [dist_zero_right,dist_zero_right] at A
  have B := mul_le_mul_of_nonneg_right h₀.small f.pos.le
  have W : Simple c i (i+1) (r/64) := by
    have := f.pos
    refine ⟨f.outside,by positivity,by omega,?_,fun _ t ↦ by omega,?_⟩
    · intro j q
      linarith only [U₀.first s j q]
    linarith only [A,T.target,p,w,B,f.pos]
  have k := e i (by omega) _ W.pos (by linarith only [f.pos]) W
  linarith only [k,d,f.pos,w,B]

end Blocks

end
end MandelbrotArea.Periods.Surgery
