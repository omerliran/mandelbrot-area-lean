module

public import MandelbrotArea.JuliaShrinking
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Area coverage using only finite critical orbit data and the periods

The thresholds depend on the reference times and on the clearance.
There is no size bound to check on the little filled sets.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}
variable {k : ℕ}

public theorem repeated (i : ℕ) (p : 0 < j) (a : 0 < δ) :
    ∃ d : ℝ, 0 < d ∧ ∃ N, ∀ c ∈ exceptional, defect i j c ≤ d →
      ∀ n ≥ N, HasLevel c (n+1) → (∀ k < n, δ ≤ ‖critical k c‖) → Close c n := by
  by_contra! h
  choose z e y n l b t o using fun k : ℕ ↦ h (1/((k:ℝ)+1)) (by positivity) k
  obtain ⟨c,v,φ,m,u⟩ := SummableOrbit.compact_exceptional.tendsto_subseq e
  have q : defect i j c ≤ 0 :=
    le_of_tendsto_of_tendsto' (((continuous_defect i j).tendsto _).comp u)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp m.tendsto_atTop) (fun k ↦ y (φ k))
  have f : IsPeriodicPt (quad c) j (point c 0 i) := by
    have t : point c 0 (j+i) = point c 0 i :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm q (norm_nonneg _)))
    exact (iterate_add_apply _ _ _ _).symm.trans t
  obtain ⟨N,w⟩ := uniform (ReturnJet.finite_of_repeat f p) (fun t ↦ v.2 (centers_subset t)) a
  obtain ⟨k,r,d⟩ := ((m.tendsto_atTop.eventually (eventually_ge_atTop N)).and
    (u.eventually w)).exists
  exact o (φ k) (d (e _) _ (r.trans (l _)) (b _) (t _))

@[expose] public def test (c : ℂ) (n : ℕ) :=
  HasLevel c (n+1) ∧ ∃ i j δ, ∃ p : 0 < j, ∃ a : 0 < δ,
    defect i j c ≤ (repeated i p a).choose ∧
    (repeated i p a).choose_spec.2.choose ≤ n ∧
    ∀ k < n, δ ≤ ‖critical k c‖

public lemma test.close (h : test c n) (e : c ∈ exceptional) : Close c n := by
  obtain ⟨u,i,j,δ,p,a,t,v,b⟩ := h
  exact (repeated i p a).choose_spec.2.choose_spec _ e t _ v u b

public theorem coverage (h : ∃ᶠ n in atTop, test c n) :
    c ∈ exceptional ∧ Ample c := by
  have l : UnboundedLevels c := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨n,v,d⟩ := frequently_atTop.mp h N
    exact ⟨n+1,by omega,d.1⟩
  have e := l.infinite.exceptional_mem
  exact ⟨e,frequent (h.mono fun _ t ↦ t.close e)⟩

public theorem obstruction (u : ¬Ample c) :
    ∀ᶠ n : ℕ in atTop, HasLevel c (n+1) →
      ∀ i j δ, ∀ p : 0 < j, ∀ a : 0 < δ,
        defect i j c ≤ (repeated i p a).choose →
        (repeated i p a).choose_spec.2.choose ≤ n →
        ∃ k < n, ‖critical k c‖ < δ := by
  have v : ¬∃ᶠ n in atTop, test c n := fun t ↦ u (coverage t).2
  filter_upwards [not_frequently.mp v] with n d l i j δ p a r m
  by_contra! t
  exact d ⟨l,i,j,δ,p,a,r,m,t⟩

end
end MandelbrotArea.Periods.Renorm.Julia
