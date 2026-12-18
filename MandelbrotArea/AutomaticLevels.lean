module

public import MandelbrotArea.TranslatedRestrictions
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
# The intersection condition on translated filled sets is automatic

A contact with a nontrivial translate lies at a repelling fixed point
of the return map. Existence of genuine returns at unbounded periods
is therefore equivalent to existence of levels at unbounded periods.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R M : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public theorem contact (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) (p : 0 < i) (l : i < q)
    (m : x ∈ filled ((quad c)^[q]) U ∩ tile c q U i) :
    (filled ((quad c)^[q]) U ∩ tile c q U i).Subsingleton ∧
      (quad c)^[q] x = x ∧ 1 < ‖deriv ((quad c)^[q]) x‖ := by
  have b := p.trans l
  have w := s.open_source
  have t : Family (Julia.body c) (tile c q U i) := .single (restricted_test b s z l.le)
  have j := (s.connected (entire _ _).continuous (iterate_open _ _) z).2
  have r := (central_family b s z).inter j t (j.image _ (entire _ _).continuous.continuousOn)
  have k := s.compact.inter_right t.finite.isClosed
  have e : filled ((quad c)^[q]) (U ∩ shifted c q U i) =
      filled ((quad c)^[q]) U ∩ tile c q U i := by rw [filled_inter,translated l.le]
  rw [← e] at k r m ⊢
  exact repelling (entire _ _).continuous (iterate_open _ _) (w.inter (shifted_open _ _ _ w))
    (injective s p l) ((iterate_entire c q).mono (subset_univ _)) k r m

public theorem level (p : 1 < q) (s : QuadraticLike ((quad c)^[q]) U V)
    (z : (0:ℂ) ∈ filled ((quad c)^[q]) U) : Level c q U V := by
  refine ⟨p,s,z,fun i k l x a y b ↦ (contact s z k l a).1 a b⟩

public theorem return_iff (h : 0 < n) : HasReturn c n ↔ HasLevel c (n+1) := by
  constructor
  · rintro ⟨U,V,s,z⟩
    exact ⟨U,V,level (by omega) s z⟩
  rintro ⟨U,V,s⟩
  exact ⟨U,V,s.restriction,s.critical⟩

public theorem infinite_iff : InfiniteReturns c ↔ UnboundedLevels c := by
  refine ⟨fun h ↦ ?_,UnboundedLevels.infinite⟩
  apply frequently_atTop.mpr
  intro i
  obtain ⟨n,l,s⟩ := frequently_atTop.mp h (i+1)
  exact ⟨n+1,by omega,(return_iff (by omega : 0 < n)).mp s⟩

end
end MandelbrotArea.Periods.Renorm.Envelope
