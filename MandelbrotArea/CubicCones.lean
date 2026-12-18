module

public import MandelbrotArea.CubicProducts
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Splitting the lattice into two cones

For d + e = 1, every pair of indices satisfies exactly one of
j ≥ k + d and k ≥ j + e. Two injective maps cover the support.
There is no extra diagonal term.
-/

open Filter Metric Function MeasureTheory Finset MandelbrotArea.Periods MandelbrotArea.Reversion
open scoped Topology Real

namespace MandelbrotArea.Three
noncomputable section

namespace ProductSeries

@[expose] public def side (h d : ℕ) (t : Triple) : Triple :=
  let (i,j,l) := t
  (h+2*d+i+2*j+2*l,j+l+d,j)

@[expose] public def flip (t : Triple) : Triple := (t.1,t.2.2,t.2.1)

@[expose] public def join (h g d e : ℕ) : Triple ⊕ Triple → Triple :=
  Sum.elim (side h d) (flip ∘ side g e)

variable {x y X Y : ℂ} {h g d e : ℕ}

public theorem side_injective (h d : ℕ) : Injective (side h d) := by
  rintro ⟨i,j,l⟩ ⟨a,b,c⟩ t
  simp only [side,Prod.mk.injEq] at *
  omega

public theorem join_injective (t : d+e=1) (h g : ℕ) : Injective (join h g d e) := by
  rintro (⟨i,j,l⟩|⟨i,j,l⟩) (⟨a,b,c⟩|⟨a,b,c⟩) v <;>
    simp only [join,Sum.elim_inl,Sum.elim_inr,comp_apply,side,flip,Prod.mk.injEq,
      Sum.inl.injEq,Sum.inr.injEq] at * <;> omega

public theorem join_cover (t : d+e=1) (h g : ℕ) :
    support (cell x y X Y h g) ⊆ Set.range (join h g d e) := by
  rintro ⟨n,j,k⟩ w
  have a := cell_support (show cell x y X Y h g (n,j,k) ≠ 0 from w)
  by_cases q : k+d ≤ j
  · refine ⟨Sum.inl (n-h-2*j,k,j-k-d),?_⟩
    simp only [join,Sum.elim_inl,side,Prod.mk.injEq,and_true]
    omega
  · refine ⟨Sum.inr (n-g-2*k,j,k-j-e),?_⟩
    simp only [join,Sum.elim_inr,comp_apply,flip,side,Prod.mk.injEq]
    simp only [true_and]
    omega

public theorem cone_decomposition (b : Small x y) (c : Small X Y) (h g : ℕ) (t : d+e=1) :
    ∑' n, pair x y X Y h g n =
      (∑' z, cell x y X Y h g (side h d z)) + ∑' z, cell X Y x y g h (side g e z) := by
  let f := cell x y X Y h g
  have i := join_injective t h g
  have s := (cell_summable b c h g).comp_injective i
  have a : Summable ((f ∘ join h g d e) ∘ Sum.inl) := s.comp_injective Sum.inl_injective
  have k : Summable ((f ∘ join h g d e) ∘ Sum.inr) := s.comp_injective Sum.inr_injective
  rw [pair_total b c,← i.tsum_eq (join_cover t h g)]
  refine (Summable.tsum_sum a k).trans ?_
  congr 1
  · apply tsum_congr
    intro z
    change cell x y X Y h g (flip (side g e z)) = _
    rw [cell,cell,flip,mul_comm]

end ProductSeries

end
end MandelbrotArea.Three
