module

public import MandelbrotArea.RescaleTwo
public import MandelbrotArea.RescaleContact
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# Two ordered, isolated return depths at each late failure of coverage
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Contacts Cluster

@[expose] public def lengthScale (B : ℝ) : ℝ := 2*B^2 + Real.exp (10^9*Real.log B)

public lemma lengthScale_large (b : 100000 ≤ B) : 144 ≤ lengthScale B := by
  unfold lengthScale
  nlinarith only [b,Real.exp_pos (10^9*Real.log B)]

public theorem Window.long_two (s : c ∈ exceptional) (b : 100000 ≤ B)
    (u : 2*K+1 ≤ (2*B^2)^2) (z : (quad c)^[n] w = 0)
    (o : ∀ y ∈ zeros c n, dist w c ≤ K*dist y c)
    (h : Window c n w v L (width (lengthScale B)) (1/192)) :
    ∃ i j l, Two c w n B i j l := by
  have g : 2*B^2 ≤ lengthScale B := le_add_of_nonneg_right (Real.exp_pos _).le
  have d : 1 ≤ 2*B^2 := by nlinarith only [b]
  have m : 6*Real.log (2*B^2)+36*π < width (lengthScale B) := by
    unfold width
    linarith only [Real.log_le_log (zero_lt_one.trans_le d) g]
  have k : 10^9*Real.log B < width (lengthScale B) := by
    have e := Real.log_le_log (Real.exp_pos (10^9*Real.log B))
      (show Real.exp (10^9*Real.log B) ≤ lengthScale B from le_add_of_nonneg_left
        (by positivity))
    rw [Real.log_exp] at e
    unfold width
    linarith only [e,Real.log_nonneg (d.trans g),Real.pi_pos]
  exact h.two s z b (by norm_num) k m o u

public theorem NearPair.two (s : c ∈ exceptional) (b : 100000 ≤ B)
    (u : 2*(K+1)+1 ≤ (2*B^2)^2) (t : NearPair c n K (rootCost (lengthScale B))) :
    ∃ w i j l, (∀ y ∈ zeros c n, dist w c ≤ (K+1)*dist y c) ∧
      Two c w n B i j l := by
  obtain ⟨w,z,o,v,L,h⟩ := t.centered (lengthScale_large b)
  obtain ⟨i,j,l,f⟩ := h.long_two s b u z o
  exact ⟨w,i,j,l,o,f⟩

/-- Every late gain with controlled derivative has two ordered short
returns unless the original parameter satisfies the coverage estimate. -/
public theorem ordered (p : 0 < δ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {c : ℂ}, c ∈ exceptional → ¬Ample c →
      ∀ {A B : ℝ}, 0 < A → 100000 ≤ B → 2*K+1 ≤ (2*B^2)^2 →
        ∀ᶠ n in atTop, ‖dyn c (n+1)‖ ≤ A → δ ≤ gain c n →
          ∃ w i j l, (∀ y ∈ zeros c n, dist w c ≤ K*dist y c) ∧
            Two c w n B i j l := by
  obtain ⟨K,o,h⟩ := forced_pair p
  refine ⟨K+1,by linarith only [o],?_⟩
  intro c s d A B a b u
  filter_upwards [h s d a (zero_lt_one.trans_le (rootCost_one (lengthScale_large b)))] with n v
  exact fun i j ↦ (v i j).two s b u

namespace Two
variable (h : Two c w n B i j l)
include h

public lemma size : 144 ≤ 2*B^2 := by nlinarith only [h.big]

public lemma long : l < i := h.short.trans h.step.prior

public lemma at_critical (s : c ∈ M) :
    B^2*‖critical l c‖ ≤ 64 ∧ (2*B^2)^2*‖critical (gap i j) c‖ ≤ 64 :=
  ⟨h.tail.small s h.pos,h.step.scale.small s (h.pos.trans h.short)⟩

end Two

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
