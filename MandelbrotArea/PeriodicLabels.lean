module

public import MandelbrotArea.PeriodicOutside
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
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Ray.Koebe.Koebe
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Extending the cyclic labels to an open neighborhood

The central label is required to lie inside the source of the
quadratic-like restriction.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Susceptibility
noncomputable section


variable {a c w z : ℂ} {f g h j : ℂ → ℂ} {n m q k l i : ℕ}


open Renorm Renorm.Julia Renorm.Expansion Renorm.Envelope
variable {x y u : ℂ} {R r δ a₀ b t B : ℝ} {S T U V : Set ℂ}

public structure Labels (c : ℂ) (q : ℕ) (U : Set ℂ) (W : ℕ → Set ℂ) : Prop where
  pos : 0 < q
  opens : ∀ i, IsOpen (W i)
  cover : ∀ i < q, orbitSet c ∩ tile c q U i ⊆ W i
  unique : ∀ i < q, ∀ j < q, ∀ z ∈ W i, z ∈ W j → i = j
  central : W 0 ⊆ U

public theorem assign (s : InfiniteReturns c) (v : Level c q U V) :
    ∃ W, Labels c q U W := by
  let P i := orbitSet c ∩ tile c q U i
  let F i j := {z | infDist z (P i) < infDist z (P j)}
  let D i := ⋂ j ∈ (Finset.range q).erase i, F i j
  let W i := D i ∩ (if i = 0 then U else univ)
  have a (i) (l : i < q) : IsCompact (P i) ∧ (P i).Nonempty := (partition s v).1 i l
  refine ⟨W,v.pos,?_,?_,?_,?_⟩
  · intro i
    refine IsOpen.inter (isOpen_biInter_finset fun j _ ↦ isOpen_lt
      (continuous_infDist_pt (P i)) (continuous_infDist_pt (P j))) ?_
    split_ifs
    · exact v.restriction.open_source
    · exact isOpen_univ
  · intro i l x m
    constructor
    · apply mem_iInter₂.mpr
      intro j t
      obtain ⟨e,g⟩ := Finset.mem_erase.mp t
      have d := Finset.mem_range.mp g
      have k : x ∉ P j := by
        intro b
        exact e ((label s v m.1).unique ⟨d,b.2⟩ ⟨l,m.2⟩)
      change infDist x (P i) < infDist x (P j)
      rw [infDist_zero_of_mem (show x ∈ P i from m)]
      exact ((a j d).1.isClosed.notMem_iff_infDist_pos (a j d).2).mp k
    · split_ifs with b
      · subst i
        have u := m.2
        rw [tile_zero] at u
        exact u 0
      · exact mem_univ _
  · intro i l j t z b k
    by_contra h
    exact lt_asymm (show infDist z (P i) < infDist z (P j) from
      mem_iInter₂.mp b.1 j (Finset.mem_erase.mpr ⟨Ne.symm h,Finset.mem_range.mpr t⟩))
      (show infDist z (P j) < infDist z (P i) from
      mem_iInter₂.mp k.1 i (Finset.mem_erase.mpr ⟨h,Finset.mem_range.mpr l⟩))
  · simp only [W,ite_true]
    exact inter_subset_right

@[expose] public def tube (c : ℂ) (q : ℕ) (W : ℕ → Set ℂ) :=
  ⋃ i ∈ Finset.range q, W i ∩ (quad c) ⁻¹' (W ((1+i)%q))

namespace Labels
variable {W : ℕ → Set ℂ} (d : Labels c q U W)
include d

public lemma tube_open : IsOpen (tube c q W) :=
  isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (d.opens i).inter
    ((d.opens _).preimage (show Continuous (quad c) by unfold quad; fun_prop))

public lemma tube_contains (s : InfiniteReturns c) (v : Level c q U V) :
    orbitSet c ⊆ tube c q W := by
  intro z m
  obtain ⟨i,⟨p,h⟩,_⟩ := label s v m
  refine mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr p, d.cover i p ⟨m,h⟩,?_⟩
  exact d.cover _ (Nat.mod_lt _ d.pos) (label_step ⟨m,h⟩ 1)

end Labels

end
end MandelbrotArea.Periods.Susceptibility
