module

public import MandelbrotArea.InfiniteReturns
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Satellite renormalizations with rotation number one half

A period 2q restriction has a single repelling meeting orbit of exact
period q. The translates a half period apart meet at its corresponding
point. Every other pair is disjoint.
-/

open Set Filter MeasureTheory Metric Function
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm
noncomputable section


/-- A period-doubling satellite restriction of period 2q. -/
public structure DoubleSatellite (c : ℂ) (q : ℕ) (U V : Set ℂ) : Prop where
  pos : 0 < q
  restriction : QuadraticLike ((quad c)^[2*q]) U V
  critical : 0 ∈ filled ((quad c)^[2*q]) U
  compact : IsCompact (filled ((quad c)^[2*q]) U)
  connected : IsConnected (filled ((quad c)^[2*q]) U)
  meet : ∃ z, minimalPeriod (quad c) z = q ∧ 1 < ‖deriv ((quad c)^[q]) z‖ ∧
    ∀ i k : ℕ, i < k → k < 2*q →
      (quad c)^[i] '' filled ((quad c)^[2*q]) U ∩
      (quad c)^[k] '' filled ((quad c)^[2*q]) U =
      if k = i+q then {(quad c)^[i] z} else ∅

@[expose] public def SatelliteDoublings (c : ℂ) :=
  ∃ (q : ℕ) (U V : ℕ → Set ℂ), 0 < q ∧
    (∀ j, DoubleSatellite c (q * 2^j) (U j) (V j)) ∧
    (∀ j, filled ((quad c)^[2*(q*2^(j+1))]) (U (j+1)) ⊆
      filled ((quad c)^[2*(q*2^j)]) (U j))

public lemma SatelliteDoublings.infinite {c : ℂ} (h : SatelliteDoublings c) :
    InfiniteReturns c := by
  obtain ⟨q,U,V,l,p,_⟩ := h
  have s : StrictMono (fun j : ℕ ↦ 2*(q*2^j)) := by
    intro i j e
    exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
      (pow_right_strictMono₀ (by decide : (1:ℕ)<2) e) l) (by decide)
  apply frequently_atTop.mpr
  intro k
  obtain ⟨j,hj⟩ := (s.tendsto_atTop.eventually (eventually_gt_atTop k)).exists
  refine ⟨2*(q*2^j)-1,by omega,U j,V j,?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ 2*(q*2^j) by omega)]
  exact ⟨(p j).restriction,(p j).critical⟩

/-- A central pairwise intersection rule propagates to the entire orbit. -/
public theorem orbit_meet {c z : ℂ} {q : ℕ} {U V K : Set ℂ}
    (h : QuadraticLike ((quad c)^[2*q]) U V) (p : 0 < q)
    (sub : K ⊆ U) (maps : MapsTo ((quad c)^[2*q]) K K)
    (hz : z ∈ K) (fix : (quad c)^[q] z = z)
    (one : ∀ i : ℕ, 0 < i → i < 2*q → ∀ x ∈ K, (quad c)^[i] x ∈ K →
      i = q ∧ (quad c)^[i] x = z)
    (i k : ℕ) (l : i < k) (b : k < 2*q) :
    (quad c)^[i] '' K ∩ (quad c)^[k] '' K =
      if k = i+q then {(quad c)^[i] z} else ∅ := by
  have f : (quad c)^[2*q] z = z := by rw [two_mul,iterate_add_apply,fix,fix]
  have e {x : ℂ} (hx : x ∈ K) (v : (quad c)^[2*q] x = z) (a : 0 < i) :
      (quad c)^[i] x = (quad c)^[i] z := by
    have t := h
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2*q)] at t v f
    obtain ⟨φ,ψ,d⟩ := t.charts
    have u := d.tail_injective (mem_image_of_mem _ (sub hx)) (mem_image_of_mem _ (sub hz))
      (v.trans f.symm)
    rw [← Nat.sub_add_cancel a,iterate_succ_apply,iterate_succ_apply,u]
  apply Subset.antisymm
  · rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,r⟩⟩
    have g := congrArg ((quad c)^[2*q-i]) r
    rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel (by omega : i ≤ 2*q),
      show 2*q-i+k=k-i+2*q by omega,iterate_add_apply] at g
    obtain ⟨a,d⟩ := one (k-i) (by omega) (by omega) _ (maps hy) (g.symm ▸ maps hx)
    rw [ite_eq_left (by omega : k = i+q)]
    rcases i.eq_zero_or_pos with rfl|u
    · have head := one k l b y hy (r.symm ▸ hx)
      exact mem_singleton_iff.mpr (r.symm.trans head.2)
    · exact mem_singleton_iff.mpr (e hx (g.symm.trans d) u)
  · split
    next a =>
      rintro _ rfl
      exact ⟨⟨_,hz,rfl⟩,⟨_,hz,by rw [a,iterate_add_apply,fix]⟩⟩
    next => exact empty_subset _

end
end MandelbrotArea.Periods.Renorm
