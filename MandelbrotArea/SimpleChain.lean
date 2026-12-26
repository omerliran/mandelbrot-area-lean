module

public import MandelbrotArea.SimpleContact
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.MetricSpace.Thickening

/-!
# An ordered nest containing every grouping period above one
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage
noncomputable section
open Envelope Julia
variable {c p x z : ℂ} {φ ψ g : ℂ → ℂ} {d N n i j : ℕ}
  {U W V Z T K : Set ℂ} {D E : ℕ → Set ℂ}

/-- Realizations of all group periods above one, starting anywhere in
the list. Consecutive entries have no intermediate grouped period. -/
public structure Nest (c : ℂ) (q : ℕ → ℕ) (U V : ℕ → Set ℂ) : Prop where
  strict : StrictMono q
  grouped : ∀ j, Grouped c (q j)
  level : ∀ j, Level c (q j) (U j) (V j)
  uncut : ∀ j, Uncut c (q j) (U j)
  next : ∀ j m, Grouped c m → q j < m → q (j+1) ≤ m

/-- No period subsequence is needed to achieve nesting or the
nonseparating contact condition. -/
public theorem all_periods (h : InfiniteReturns c) :
    ∃ (q : ℕ → ℕ) (U V : ℕ → Set ℂ), Nest c q U V ∧
      ∀ d, 1 < d → (Grouped c d ↔ d ∈ range q) := by
  let P (n : ℕ) := 1 < n ∧ Grouped c n
  have inf : (ofPred P).Infinite := by
    apply infinite_of_forall_exists_gt
    intro n
    obtain ⟨d,l,b⟩ := frequently_atTop.mp (unbounded_grouped h) (n+2)
    exact ⟨d,⟨by omega,b⟩,by omega⟩
  let q := Nat.nth P
  have strict := Nat.nth_strictMono inf
  have m (j : ℕ) : 1 < q j ∧ Grouped c (q j) := Nat.nth_mem_of_infinite inf j
  have full (d : ℕ) (a : 1 < d) : Grouped c d ↔ d ∈ range q := by
    rw [show range q = ofPred P from Nat.range_nth_of_infinite inf]
    exact ⟨fun b ↦ ⟨a,b⟩,fun b ↦ b.2⟩
  have lev (j : ℕ) : ∃ U V, Level c (q j) U V := (m j).2.level h (m j).1
  choose U V s using lev
  refine ⟨q,U,V,⟨strict,fun j ↦ (m j).2,s,fun j ↦ (m j).2.uncut h (s j),?_⟩,full⟩
  intro j d b l
  obtain ⟨i,rfl⟩ := (full d ((m j).1.trans l)).mp b
  exact strict.monotone (Nat.succ_le_of_lt (strict.lt_iff_lt.mp l))

namespace Nest

variable {q : ℕ → ℕ} {F G : ℕ → Set ℂ} (a : Nest c q F G)
include a

public theorem divides (l : i < j) : q i ∣ q j :=
  (a.grouped i).dvd (a.grouped j) (a.strict l)

public theorem nested (l : i < j) :
    filled ((quad c)^[q j]) (F j) ⊆ filled ((quad c)^[q i]) (F i) :=
  Envelope.levels_nested (a.level i) (a.level j) (a.divides l)

public theorem transition (h : InfiniteReturns c) (j : ℕ) :
    Primitive c (q (j+1)) (F (j+1)) (G (j+1)) ∨
      ∃ x, Grouping c (q (j+1)) (F (j+1)) (q j) x ∧ minimalPeriod (quad c) x = q j ∧
        1 < ‖deriv ((quad c)^[q j]) x‖ ∧
        piece c (q (j+1)) (F (j+1)) (q j) 0 ⊆ filled ((quad c)^[q j]) (F j) :=
  consecutive h (a.grouped j) (a.level j) (a.level (j+1))
    (a.strict (Nat.lt_succ_self _)) (a.next j)

public lemma tail (i : ℕ) :
    Nest c (fun j ↦ q (i+j)) (fun j ↦ F (i+j)) (fun j ↦ G (i+j)) := by
  refine ⟨fun _ _ l ↦ a.strict (Nat.add_lt_add_left l _),
    fun _ ↦ a.grouped _,fun _ ↦ a.level _,fun _ ↦ a.uncut _,?_⟩
  intro j m b l
  exact a.next (i+j) m b l

end Nest

end
end MandelbrotArea.Periods.Renorm.Coverage
