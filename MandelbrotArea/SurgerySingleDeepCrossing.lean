module

public import MandelbrotArea.SurgerySingleDeepSibling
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
# Crossings after the short initial segment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace SingleDeep

open Visits
open scoped Classical
open Expansion Julia Envelope Recurrence Susceptibility
open Punctures Rescaling Growth
open Punctures.Preimages Schottky

variable {H G : ↑components} {D d η ι K σ α : ℝ} {p q ℓ : ℕ}

open FiniteSheet Rigidity OneBranch
open Ramified.Landing.FullPull


namespace Simple
variable (a₀ : Simple c j m r)
include a₀

public lemma crossing (u : j < i) (l : i ≤ m) (t : 0 < d) (h : d ≤ r^2)
    (v : 0 < M) (y : ∀ k ≤ j, M ≤ ‖dyn c k‖)
    (G : Pullback c w i (d/8192*M/1024) g) (b : c ∈ g '' disk) :
    dist ((quad c)^[j+1] (g 0)) (critical (j+1) c) ≤ d/2 := by
  let k := i-(j+1)
  have a : k ≤ j := by unfold k;have := a₀.short;omega
  have a' : k+(j+1) ≤ m := by unfold k;omega
  have f := Backward.through G (show k ≤ i from Nat.sub_le _ _)
  rw [show i-k=j+1 by unfold k; omega] at f
  obtain ⟨g',F,o⟩ := a₀.sibling a a' (by positivity : 0 < d/8192) (by linarith only [t,h]) v y
  obtain ⟨w,e,z⟩ := b
  have q := Cascade.midpoint f F e (by rw [comp_apply,z,o,← critical_eq])
  rw [comp_apply,o] at q
  have U := mul_le_mul_of_nonneg_left (a₀.slope a a' v y)
    (dist_nonneg (x:=(quad c)^[j+1] (g 0)) (y:=critical (j+1) c))
  apply le_of_mul_le_mul_right _ v
  linarith only [q,U,mul_pos t v]

end Simple

end SingleDeep

end
end MandelbrotArea.Periods.Surgery
