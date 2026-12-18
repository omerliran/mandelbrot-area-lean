module

public import MandelbrotArea.GuardedDrop
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# A sufficient gap measured by a positive power of the derivative
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky
namespace Contacts
variable {F : ℂ → ℂ} {d M T ε η : ℝ} {U : Set ℂ} {I : Finset ℂ}

open Cluster

open Carve

public lemma Gap.weaken (s : Gap c H δ) (k : t ≤ δ) : Gap c H t :=
  ⟨s.1,fun _ m ↦ s.2 _ (ball_subset_ball
    (mul_le_mul_of_nonneg_right (add_le_add_right k 1) dist_nonneg) m)⟩

@[expose] public def demand (L K : ℝ) := Preimages.cost (1+L*K^2)

public lemma demand_one (p : 0 < L) (K : ℝ) : 1 ≤ demand L K :=
  Preimages.cost_large (le_add_of_nonneg_right (by positivity))

public lemma price (p : 0 < L) (k : 0 < t) (l : t ≤ 1)
    (b : demand L K ≤ δ * t^5) :
    ∃ B : ℝ, 1 ≤ B ∧ Preimages.cost B ≤ δ ∧ L*K^2 ≤ B*t^5 := by
  have w := pow_pos k 5
  refine ⟨1+L*K^2/t^5,le_add_of_nonneg_right (by positivity),?_,?_⟩
  · apply le_of_mul_le_mul_right _ w
    rw [Preimages.cost,add_mul,mul_assoc (10^100:ℝ),add_mul,div_mul_cancel₀ _ w.ne']
    rw [demand,Preimages.cost] at b
    have z := pow_le_one₀ k.le l (n:=5)
    linarith only [b,z,mul_le_mul_of_nonneg_left z (gapCost_pos 4096).le]
  rw [add_mul,div_mul_cancel₀ _ w.ne']
  linarith only [w]

variable {κ β : ℝ}

public lemma depth_of_gap (o : c ∉ attracting) (p : 0 < L)
    (s : Sample c n κ β L) (u : period H = n+1) (g : Gap c H δ)
    (e : demand L K ≤ δ * Carve.mass c n κ β ^ 5) :
    Gap c H 1 ∧ Deep c (period H-1) K := by
  obtain ⟨B,v,t,h⟩ := price p s.positive s.one e
  refine ⟨g.weaken ((Preimages.cost_large v).trans t),?_⟩
  have j : period H-1 = n := by omega
  rw [j]
  by_cases a : 0 < n
  · apply s.deep p (one_pos.trans_le v) h
    rw [← j]
    exact Preimages.drop_of_gap o (by omega) v t g
  intro i l
  omega

public theorem sample_gap (p : 0 < L) (v : 0 < A) :
    ∃ D T : ℝ, 1 ≤ D ∧ 0 < T ∧
      ∀ {c : ℂ} {n : ℕ} {κ β δ : ℝ} {H : ↑components}, c ∉ attracting →
        Sample c n κ β L → ‖dyn c (n+1)‖ ≤ A → period H = n+1 →
        Gap c H δ → D ≤ δ * Carve.mass c n κ β ^ 5 →
        dist c (central H).val * jac H ≤ T := by
  obtain ⟨K,C,_,t,j⟩ := estimate one_pos v
  refine ⟨demand L K,C,demand_one p K,t,?_⟩
  intro c n κ β δ H o s r u g b
  obtain ⟨k,z⟩ := depth_of_gap o p s u g b
  exact j o k z (by rwa [u])

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
