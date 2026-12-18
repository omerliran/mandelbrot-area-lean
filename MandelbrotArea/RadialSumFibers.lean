module

public import MandelbrotArea.RadialSumControl
public import MandelbrotArea.FiniteCircle
public import MandelbrotArea.AllSatellites
public import MandelbrotArea.BoundaryDerivative
public import MandelbrotArea.LauricellaCauchy
public import MandelbrotArea.GeometricPeriod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# All period divisors at a fixed interior multiplier
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real ComplexConjugate

namespace MandelbrotArea.Periods.RadialSum
noncomputable section

open NeutralCycle Arc
variable {U V T : ↑components} {a b c z w : ℂ} {n i j k m p q d : ℕ}
  {f g R : ℂ → ℂ} {r s x y B : ℝ}

namespace Spectrum

@[expose] public def families (m : ℕ) := m.divisors.biUnion Collar.block

public lemma families_iff (h : 0 < m) : U ∈ families m ↔ period U ∣ m := by
  rw [families,Finset.mem_biUnion]
  simp only [Nat.mem_divisors,Collar.mem_block]
  constructor
  · rintro ⟨p,⟨v,_⟩,j⟩
    exact j.symm ▸ v
  · exact fun d ↦ ⟨_,⟨d,h.ne'⟩,rfl⟩

public lemma inside (U : ↑components) (e : ‖w‖ < 1) : extended U w ∈ U.val := by
  have v := mem_ball_zero_iff.mpr e
  rw [restrict U v,← Dirichlet.image U]
  exact mem_image_of_mem _ v

public lemma univocal (e : ‖w‖ < 1) (f : ‖z‖ < 1) (d : extended U w = extended V z) :
    U = V ∧ w = z := by
  have v : U = V := by
    by_contra t
    exact disjoint_left.mp (components_disjoint U.property V.property (fun l ↦ t (Subtype.ext l)))
      (inside U e) (d.symm ▸ inside V f)
  subst V
  have a := mem_ball_zero_iff.mpr e
  have b := mem_ball_zero_iff.mpr f
  rw [restrict U a,restrict U b] at d
  exact ⟨rfl,(inverseBranch _).injective a b d⟩

public lemma on_disk (U : ↑components) (e : ‖w‖ < 1) :
    ∃ z, Attracts (extended U w) z (period U) ∧ mulAt (extended U w) z (period U) = w := by
  have v := mem_ball_zero_iff.mpr e
  rw [restrict U v]
  have y := (inverseBranch (central U)).multiplier v
  have l : index (central U) + 1 = period U := by
    rw [index,central_spec,Nat.sub_add_cancel (period_pos U)]
  rw [l] at y
  exact ⟨_,y⟩

public lemma lift (i : Attracts c z p) (h : 0 < m) (d : p ∣ m) :
    Attracts c z m ∧ mulAt c z m = mulAt c z p ^ (m/p) := by
  have v := (state c z p).2.iterate z i.fix (m/p)
  rw [← iterate_mul,Nat.mul_div_cancel' d] at v
  have f : (quad c)^[m] z = z := by
    conv => lhs; rw [← Nat.mul_div_cancel' d,iterate_mul,iterate_fixed i.fix]
  have b := Nat.div_pos (Nat.le_of_dvd h d) i.pos
  exact ⟨⟨h,f,_,v,by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (mulAt_small i) b.ne'⟩,
    (state c z m).2.unique v⟩

public lemma agrees (h : 0 < m) (e : Attracts c z m) (v : Attracts c w m) :
    mulAt c z m = mulAt c w m := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact same_multiplier e v

public lemma label (h : 0 < m) (e : Attracts c z m) :
    ∃ U ∈ families m, ∃ w, ‖w‖ < 1 ∧ extended U w = c ∧
      w ^ (m / period U) = mulAt c z m := by
  have t : c ∈ test m := mem_test.mpr ⟨z,e⟩
  have d : c ∈ ⋃ U : ↑components, U.val := by
    rw [components_cover]; exact mem_iUnion.mpr ⟨m,t⟩
  obtain ⟨U,u⟩ := mem_iUnion.mp d
  have l := ((test_of_layer (period_spec U u) m).mp t).2
  rw [← Dirichlet.image U] at u
  obtain ⟨w,v,j⟩ := u
  have r := mem_ball_zero_iff.mp v
  have b := (restrict U v).trans j
  obtain ⟨y,x,a⟩ := on_disk U r
  rw [b] at x a
  obtain ⟨g,b'⟩ := lift x h l
  exact ⟨U,(families_iff h).mpr l,w,r,b,by rw [← a,← b',agrees h g e]⟩

open Polynomial

public lemma families_bound (h : 0 < m) : (families m).card ≤ 2^(m-1) := by
  let C := ((gleason (m-1)).aroots ℂ).toFinset
  have y (U : ↑components) (e : U ∈ families m) : (central U).val ∈ C := by
    have i := (index_spec (central U)).1
    rw [index,central_spec,← zero_start,Nat.sub_add_cancel (period_pos U)] at i
    have j : critical (m-1) (central U).val = 0 := by
      rw [← zero_start,Nat.sub_add_cancel h]
      obtain ⟨k,t⟩ := (families_iff h).mp e
      rw [t,iterate_mul,iterate_fixed i]
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
      ⟨(gleason_monic _).1.ne_zero,(gleason_eval _ _).trans j⟩)
  have v : (families m).card ≤ C.card := by
    refine Finset.card_le_card_of_injOn (fun U ↦ (central U).val) y ?_
    exact fun U _ V _ d ↦ (central_spec U).symm.trans
      ((congrArg componentOf (Subtype.ext d)).trans (central_spec V))
  refine v.trans ((Multiset.toFinset_card_le _).trans ?_)
  rw [aroots_def]
  refine (card_roots' _).trans ?_
  exact natDegree_map_le.trans_eq (gleason_monic _).2

end Spectrum

end
end MandelbrotArea.Periods.RadialSum
