module

public import MandelbrotArea.IsolatedNesting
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
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Period divisibility implies nesting

The filled set of a genuine quadratic-like return containing zero is
unique at its period. It lies inside that of every return of dividing
period. No hypotheses on the intersections of the translates enter
either statement.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public lemma central_family (p : 0 < q) (s : QuadraticLike ((quad c)^[q]) U V)
    (a : (0:ℂ) ∈ filled ((quad c)^[q]) U) :
    Family (Julia.body c) (filled ((quad c)^[q]) U) := by
  rw [← tile_zero]
  exact .single (restricted_test p s a (Nat.zero_le _))

public lemma overlap (p : 0 < q) (s : QuadraticLike ((quad c)^[q]) U V)
    (a : (0:ℂ) ∈ filled ((quad c)^[q]) U) (l : 0 < n)
    (t : QuadraticLike ((quad c)^[n]) P Q) (b : (0:ℂ) ∈ filled ((quad c)^[n]) P) :
    IsPreconnected (filled ((quad c)^[q]) U ∩ filled ((quad c)^[n]) P) :=
  (central_family p s a).inter (s.connected (entire c q).continuous (iterate_open _ _) a).2
    (central_family l t b) (t.connected (entire c n).continuous (iterate_open _ _) b).2

public theorem nested (p : 0 < q) (s : QuadraticLike ((quad c)^[q]) U V)
    (a : (0:ℂ) ∈ filled ((quad c)^[q]) U) (l : 0 < n)
    (t : QuadraticLike ((quad c)^[n]) P Q) (b : (0:ℂ) ∈ filled ((quad c)^[n]) P)
    (d : q ∣ n) : filled ((quad c)^[n]) P ⊆ filled ((quad c)^[q]) U := by
  have u := overlap p s a l t b
  have o := iterate_open c n
  obtain ⟨m,rfl⟩ := d
  have r := Nat.pos_of_mul_pos_left l
  rw [iterate_mul] at t b u o ⊢
  exact nesting s (entire c q).continuous r t o ⟨a,b⟩ u

public theorem unique (p : 0 < q) (s : QuadraticLike ((quad c)^[q]) U V)
    (a : (0:ℂ) ∈ filled ((quad c)^[q]) U) (t : QuadraticLike ((quad c)^[q]) P Q)
    (b : (0:ℂ) ∈ filled ((quad c)^[q]) P) :
    filled ((quad c)^[q]) U = filled ((quad c)^[q]) P :=
  (nested p t b p s a dvd_rfl).antisymm (nested p s a p t b dvd_rfl)

public theorem levels_nested (s : Level c q U V) (t : Level c n P Q) (d : q ∣ n) :
    filled ((quad c)^[n]) P ⊆ filled ((quad c)^[q]) U :=
  nested s.pos s.restriction s.critical t.pos t.restriction t.critical d

end
end MandelbrotArea.Periods.Renorm.Envelope
