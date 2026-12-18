module

public import MandelbrotArea.SurgeryInducedTheta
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
# Hyperbolic comparison along one retained orbit segment
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ENNReal

namespace MandelbrotArea.Periods.Surgery
noncomputable section

open Renorm Renorm.Contraction Renorm.Contraction.Carve Univalent.Cut

variable {c x y z w v a : ℂ} {n i j k m : ℕ}
  {r R t b s τ L C P M B A ε δ σ : ℝ} {S U E : Set ℂ}
  {f g φ ψ : ℂ → ℂ} {κ β : ℂ → ℝ} {h : ℂ ≃ₜ ℂ} {V : ↑components}

namespace Induced

open scoped ComplexConjugate
open Visits

variable {T W D : Set ℂ} {q p : ℕ} {F G : ℂ → ℂ}

/-- A finite orbit in the critical value domain, with time counted
in blocks of q ordinary iterates. -/
public structure Track (c : ℂ) (q : ℕ) (S W : Set ℂ) (n : ℕ) : Prop where
  proper : QuadraticLike ((quad c)^[q]) S W
  positive : 0 < q
  inside : ∀ i ≤ n, critical (i*q) c ∈ quad c '' S
  repels : NoShort c (n*q)

namespace Track
variable (h₀ : Track c q S W n) (P : Coordinates (quad c '' S))
include h₀

public lemma initial : c ∈ quad c '' S := by
  simpa only [Nat.zero_mul,critical,id_eq] using h₀.inside 0 (Nat.zero_le _)

public lemma weaken (l : i ≤ n) : Track c q S W i :=
  ⟨h₀.proper,h₀.positive,fun j t ↦ h₀.inside j (t.trans l),
   h₀.repels.weaken (Nat.mul_le_mul_right _ l)⟩

public lemma same (l : i < n) (e : critical (i*q) c = critical (n*q) c) :
    theta P c q i ≤ theta P c q n := by
  unfold theta
  rw [e]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (equal_segment h₀.repels (Nat.mul_lt_mul_of_pos_right l h₀.positive) e)
    (P.positive h₀.initial).le) (P.positive (h₀.inside n le_rfl)).le

public lemma test (l : i < n) (p : 0 < R) (k : R ≤ 1)
    (w : ∀ j < n-i, R ≤ P.sep (critical (j*q) c) (critical (n*q) c))
    (a : 0 < b) (v : b ≤ 1) :
    b*R*theta P c q i ≤
      (1+b)^2 * (P.sep (critical (i*q) c) (critical (n*q) c) + b*R) * theta P c q n := by
  obtain ⟨g,d⟩ := pull P h₀.proper h₀.positive h₀.inside l.le p k w
  have f := d.closed (h₀.repels _ (Nat.mul_le_mul_right q (Nat.sub_le _ _))) a v
  rw [mul_assoc,← d.relate l.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right f (theta_nonneg _ _ _ _)
end Track
end Induced

end
end MandelbrotArea.Periods.Surgery
