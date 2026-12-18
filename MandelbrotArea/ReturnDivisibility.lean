module

public import MandelbrotArea.HighPeriods
public import MandelbrotArea.PeriodCrossing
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
# Cofinal divisibility and nesting

For each prescribed finite range, the deep levels are simultaneous
multiples of all levels in that range. This holds uniformly at nearby
parameters whenever the two levels exist there. No assertion is made
that every pair of periods is comparable.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Envelope
noncomputable section


variable {A B H S U V D : Set ℂ} {a b c z x y : ℂ}
variable {f g φ : ℂ → ℂ} {r R : ℝ} {q i j n : ℕ}
variable {K X W P Q : Set ℂ} {m : ℕ}

public theorem divisibility_near (s : InfiniteReturns c) (m : ℕ) :
    ∃ N, ∀ᶠ z in 𝓝 c, ∀ n ≥ N, ∀ q ≤ m, HasLevel z q → HasLevel z n → q ∣ n := by
  obtain ⟨N,w⟩ := high_periods s m
  refine ⟨max N (m+1),?_⟩
  filter_upwards [w] with z a n j q l u t
  obtain ⟨U,V,b⟩ := u
  obtain ⟨P,Q,d⟩ := t
  by_contra v
  obtain ⟨x,r,e⟩ := not_divides b d (by omega) v
  exact a _ (by omega) _ _ d x ⟨0,d.pos,by rwa [tile_zero]⟩ _ b.pos l e

public theorem divisibility (s : InfiniteReturns c) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ q ≤ m, HasLevel c q → HasLevel c n → q ∣ n := by
  obtain ⟨N,w⟩ := divisibility_near s m
  exact eventually_atTop.mpr ⟨_,w.self_of_nhds⟩

public theorem tower_nested (s : Level c q U V) (t : Level c n P Q) (d : q ∣ n) :
    tower c n P ⊆ tower c q U := by
  rintro _ ⟨i,_,x,b,rfl⟩
  exact ⟨i%q,Nat.mod_lt _ s.pos,push (levels_nested s t d b) i⟩

public theorem cofinal (s : InfiniteReturns c) (m : ℕ) :
    ∃ n > m, HasLevel c n ∧ ∀ q ≤ m, HasLevel c q → q ∣ n := by
  obtain ⟨n,h,p,e⟩ := ((infinite_iff.mp s).and_eventually
    ((eventually_gt_atTop m).and (divisibility s m))).exists
  exact ⟨n,p,h,fun q l t ↦ e q l t h⟩

public theorem cofinal_chain (s : InfiniteReturns c) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ (∀ i, HasLevel c (t i)) ∧
      (∀ i, t i ∣ t (i+1)) ∧ (∀ q, HasLevel c q → ∀ᶠ i in atTop, q ∣ t i) := by
  choose F a b h using cofinal s
  let t (i : ℕ) := F^[i+1] 1
  have e (i) : t (i+1) = F (t i) := iterate_succ_apply' F _ 1
  have l : StrictMono t := strictMono_nat_of_lt_succ fun i ↦ by rw [e]; exact a _
  have u (i) : HasLevel c (t i) := by unfold t; rw [iterate_succ_apply']; exact b _
  refine ⟨t,l,u,fun i ↦ ?_,fun q g ↦ ?_⟩
  · rw [e]; exact h _ _ le_rfl (u _)
  exact (l.tendsto_atTop.eventually (divisibility s q)).mono fun i d ↦ d q le_rfl g (u i)

end
end MandelbrotArea.Periods.Renorm.Envelope
