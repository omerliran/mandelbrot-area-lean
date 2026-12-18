module

public import MandelbrotArea.FoldCount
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
Coverage and the necessary proliferation of connected pullbacks at bounded-derivative returns.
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

namespace Folds
variable {V : Set ℂ} {J : Finset ℕ} {φ ψ : ℂ → ℂ}

open Cluster

@[expose] public def Test (c : ℂ) (n : ℕ) (C : ℝ) (m : ℕ) :=
  Sparse c n (C * ‖critical n c‖) m

public theorem bunch (p : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 1 < C ∧ ∃ q : ℕ, ∀ {c : ℂ} {H : ↑components}, c ∉ attracting →
      Gap c H δ → Test c (period H-1) C m → Bunch c H (δ/2) q := by
  obtain ⟨C,b,q,h⟩ := few (ratio δ) m
  refine ⟨C,b,q,?_⟩
  intro c H o w u
  obtain ⟨R,D,v,s,l,k,j,t⟩ := w.core p o
  exact bunch_of_few w.1 (h v s l k j t u) (center_dist_pos o H) (half_pos p)

public theorem estimate (p : 0 < δ) (m : ℕ) (s : 0 < A) :
    ∃ C K : ℝ, 1 < C ∧ 0 < K ∧ ∀ {c : ℂ} {H : ↑components}, c ∉ attracting →
      Gap c H δ → Test c (period H-1) C m → ‖dyn c (period H)‖ ≤ A →
      dist c (central H).val * jac H ≤ K := by
  obtain ⟨C,e,q,h⟩ := bunch p m
  obtain ⟨K,t,k⟩ := equal_estimate q (half_pos p) s
  exact ⟨C,K,e,t,fun u v w ↦ k u (h u v w)⟩

public theorem coverage (p : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 1 < C ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → 0 < A →
      (∃ᶠ n in atTop, ∃ H : ↑components, n ≤ period H ∧
        Gap c H δ ∧ Test c (period H-1) C m ∧ ‖dyn c (period H)‖ ≤ A) → Ample c := by
  obtain ⟨C,e,q,h⟩ := bunch p m
  refine ⟨C,e,?_⟩
  intro c A u v w
  apply equal_coverage u q (half_pos p) v
  exact w.mono (fun _ ⟨H,l,x,y,z⟩ ↦ ⟨H,l,h u x y,z⟩)

public theorem many (p : 0 < δ) (m : ℕ) :
    ∃ C : ℝ, 1 < C ∧ ∀ {c : ℂ} {A : ℝ}, c ∉ attracting → ¬Ample c → 0 < A →
      ∀ᶠ n in atTop, ‖dyn c n‖ ≤ A → ∀ H : ↑components, period H = n → Gap c H δ →
        ∃ J : Finset ℕ, m < J.card ∧
          ∀ i ∈ J, Encounter c c (n-1) (C * ‖critical (n-1) c‖) i := by
  obtain ⟨C,e,w⟩ := coverage p m
  refine ⟨C,e,?_⟩
  intro c A u k l
  by_contra! z
  refine k (w u l (z.mono ?_))
  rintro n ⟨v,H,t,b,h⟩
  refine ⟨H,t.ge,b,?_,by rwa [t]⟩
  rw [t]
  intro J d
  by_contra! m
  obtain ⟨i,x,y⟩ := h J m
  exact y (d _ x)

public theorem records :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℂ, InfiniteReturns c →
      (∃ᶠ n in atTop, Low c A n) ∧
      (Ample c ∨ ∀ δ : ℝ, 0 < δ → ∀ m : ℕ, ∃ C : ℝ, 1 < C ∧
        ∀ᶠ n in atTop, Low c A n → ∀ H : ↑components, period H = n → Gap c H δ →
          ∃ J : Finset ℕ, m < J.card ∧ ∀ i ∈ J,
            Encounter c c (n-1) (C * ‖critical (n-1) c‖) i) := by
  obtain ⟨A,v,h⟩ := frequent_low
  refine ⟨A,v,fun c s ↦ ⟨h c s,or_iff_not_imp_left.mpr ?_⟩⟩
  intro k δ p m
  obtain ⟨C,t,b⟩ := many p m
  refine ⟨C,t,?_⟩
  filter_upwards [b s.exceptional_mem.2 k (one_pos.trans_le v)] with n a
  exact fun u ↦ a u.bounded

end Folds

end Contacts

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
