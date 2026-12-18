module

public import MandelbrotArea.RegularDiameters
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Shrinking all connected pullbacks of a fixed critical disk

Repeated critical encounters halve the scale. If there are few
encounters, one univalent segment must be long. The argument uses a
finite induction for each prescribed tolerance and needs no rate of
expansion outside the filled set.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

namespace Small
variable (s : Small c τ δ)
include s

public theorem uniform_small (p : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ R, 0 < R → R ≤ η → ∀ n S, IsPreconnected S →
      MapsTo ((quad c)^[n]) S (ball 0 R) → Narrow S ε := by
  obtain ⟨a,d,g⟩ := regular_small s.returns p
  refine ⟨min a δ,lt_min d s.scale,?_⟩
  intro R u l n S k t
  induction n using Nat.strong_induction_on generalizing R with
  | h n ih =>
    intro x m y b
    rcases s.split u (l.trans (min_le_right _ _)) k ⟨_,m⟩ t with ⟨h,_⟩|⟨j,_,e,w,_⟩
    · exact g _ (l.trans (min_le_left _ _)) _ _ h _ m _ b
    exact ih j (by omega) _ (half_pos u) ((half_lt_self u).le.trans l) w _ m _ b

public lemma one_scale (a : 0 < R) (u : R ≤ δ) (p : 0 < ε)
    (t : ∀ᶠ n : ℕ in atTop, ∀ S, IsPreconnected S →
      MapsTo ((quad c)^[n]) S (ball 0 (R/2)) → Narrow S ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S, IsPreconnected S →
      MapsTo ((quad c)^[n]) S (ball 0 R) → Narrow S ε := by
  obtain ⟨N,h⟩ := eventually_atTop.mp t
  obtain ⟨σ,d,g⟩ := finite c N p
  obtain ⟨B,l⟩ := eventually_atTop.mp (regular_deep s.returns a d)
  filter_upwards [regular_deep s.returns a p,eventually_ge_atTop (B+N)] with n f b S k v x m y j
  rcases s.split a u k ⟨_,m⟩ v with ⟨q,_⟩|⟨i,o,e,w,r⟩
  · exact f S q _ m _ j
  rcases le_or_gt N i with t|t
  · exact h _ t S k w _ m _ j
  exact g (i+1) t S k (l o (by omega) _ r) _ m _ j

public theorem shrink (a : 0 < R) (u : R ≤ δ) : Shrinks c 0 R := by
  intro ε p
  obtain ⟨η,d,j⟩ := s.uniform_small p
  have l := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R)
  rw [mul_zero] at l
  obtain ⟨m,h⟩ := (l.eventually_lt_const d).exists
  clear l
  induction m generalizing R with
  | zero =>
    rw [pow_zero,mul_one] at h
    exact Eventually.of_forall (j R a h.le)
  | succ m ih =>
    exact s.one_scale a u p (ih (half_pos a) ((half_lt_self a).le.trans u)
      (by rw [pow_succ] at h; linarith))

end Small

end
end MandelbrotArea.Periods.Renorm.Contraction
