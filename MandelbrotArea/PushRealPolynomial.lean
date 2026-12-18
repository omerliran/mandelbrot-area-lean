module

public import MandelbrotArea.PushPolynomial
public import MandelbrotArea.RealJets
public import MandelbrotArea.RealCoverage
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Ray.Koebe.DiskArea
import Ray.Misc.Complex
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Real levels with fast recurrence, without derivative hypotheses
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Pushforward
noncomputable section

variable {a b c x y z w : ℂ} {i j k m n : ℕ} {R r t L A B C ε δ : ℝ} {S U V : Set ℂ}
  {f g : ℂ → ℝ} {F G H P : ℂ → ℂ} {X D : ℕ → ℂ}

open Renorm Renorm.Visits Renorm.Recurrence

namespace Layer

open Renorm.RealBounds

variable {d : ℝ} {q : ℕ}

@[expose] public def RealPlunge (d : ℝ) (q : ℕ) :=
  ∃ B : ℝ, 0 < B ∧ (∀ i, 0 < i → i < q → B ≤ |Q d i|) ∧
    2^66 * (q:ℝ)^20 * |Q d q| ≤ B^5

public lemma RealPlunge.complex (h : RealPlunge d (n+1)) : Plunge d n := by
  obtain ⟨B,p,u,y⟩ := h
  refine ⟨B,p,?_,?_⟩
  · intro i l
    rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
    exact u (i+1) (by omega) (by omega)
  rw [crit_Q,Complex.norm_real,Real.norm_eq_abs]
  push_cast at y
  exact y

public theorem RealPlunge.center (h : RealPlunge d q) (r : Row d q) (l : 1 < q) :
    ∃ G : ↑components, period G = q ∧ score d G ≤ 16512^2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  obtain ⟨G,b,t⟩ := h.complex.find r.infinite.infinite (by omega)
  exact ⟨G,b,t.trans (pow_le_pow_left₀ (by positivity) (by linarith [r.multiplier.2]) _)⟩

public theorem real_coverage (h : ∃ᶠ q in atTop, HasLevel d q ∧ RealPlunge d q) :
    InfiniteReturns d ∧ (d:ℂ) ∈ exceptional ∧ Ample d := by
  have a : UnboundedLevels d := h.mono (fun _ v ↦ v.1)
  apply And.intro a.infinite
  apply And.intro a.infinite.exceptional_mem
  apply coverage a.infinite (by norm_num : (0:ℝ) < 172/3)
  apply frequently_atTop.mpr
  intro k
  obtain ⟨q,b,t,w⟩ := frequently_atTop.mp h (k+1)
  have r : Row d q := ⟨a,Or.inr t⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  exact ⟨n,by omega,r.multiplier.2.le,w.complex⟩

public theorem real_obstruction (v : ¬ Ample d) :
    ∀ᶠ q in atTop, HasLevel d q → ∀ B : ℝ, 0 < B →
      (∀ i, 0 < i → i < q → B ≤ |Q d i|) → B^5 < 2^66 * (q:ℝ)^20 * |Q d q| := by
  have h := not_frequently.mp (fun h ↦ v (real_coverage (d:=d) h).2.2)
  filter_upwards [h] with i y l B b u
  exact lt_of_not_ge fun t ↦ y ⟨l,B,b,u,t⟩

end Layer

end
end MandelbrotArea.Periods.Pushforward
