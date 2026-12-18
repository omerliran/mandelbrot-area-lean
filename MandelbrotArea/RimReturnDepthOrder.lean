module

public import MandelbrotArea.RimReturnCover
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Comparing compact inverse disks of different target radii
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Overlap

public lemma reindex (h : Chart c d i (linear d) g) (l : d ≤ 1024*R) (b : 0 < d) :
    Chart c R i (linear d) g :=
  { h with bound := (maps b).mono_right (ball_subset_ball l) }

public lemma linear_slope (b : 0 < d) : ‖deriv (linear d) 0‖ = d := by
  have E : deriv (linear d) 0 = (d:ℂ) := by
    change deriv (fun y : ℂ ↦ (d:ℂ)*y) 0 = (d:ℂ)
    simpa only [mul_one] using ((hasDerivAt_id' (0:ℂ)).const_mul (d:ℂ)).deriv
  rw [E,Complex.norm_real,Real.norm_of_nonneg b.le]

public lemma disk_order (h : Chart c d i (linear d) g)
    (H : Chart c e i (linear e) G) (b : 0 < e) (p : e ≤ d) (u : r < α) (q : α < 1)
    (y : (g '' closedBall 0 r ∩ G '' closedBall 0 α).Nonempty) :
    G '' closedBall 0 α ⊆ g '' closedBall 0 α := by
  let J := linear (e/d)
  have c₀ := b.trans_le p
  have v : 0 < e/d := by positivity
  have w : e/d ≤ 1 := (div_le_one c₀).mpr p
  have s := (initial c v).1.source
  have L (x : ℂ) : ‖J x‖ ≤ ‖x‖ := by
    rw [show J x = linear (e/d) x from rfl,norm_linear v]
    exact mul_le_of_le_one_left (norm_nonneg _) w
  have M : MapsTo J disk disk :=
    fun _ k ↦ mem_ball_zero_iff.mpr ((L _).trans_lt (mem_ball_zero_iff.mp k))
  have E (x : ℂ) : linear d (J x) = linear e x := by
    unfold J linear
    rw [Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr c₀.ne')]
  have K : Chart c e i (linear e) (g ∘ J) := by
    refine ⟨H.target,H.base,H.bound,⟨?_,h.source.inj.comp s.inj M⟩,?_⟩
    · exact fun _ a ↦ (h.source.ana _ (M a)).comp (s.ana _ a)
    intro x t
    rw [comp_apply,h.solves _ (M t),E]
  obtain ⟨_,⟨x,f,rfl⟩,⟨z,a,m⟩⟩ := y
  have X : x ∈ disk := closedBall_subset_ball (u.trans q) f
  have Z : z ∈ disk := closedBall_subset_ball q a
  have Y : x = J z :=
    h.target.inj X (M Z) (by rw [E,← h.solves _ X,← H.solves _ Z,m])
  have A := same K H ⟨g x,⟨z,Z,congrArg g Y.symm⟩,⟨z,Z,m⟩⟩
  rintro _ ⟨t,n,rfl⟩
  exact ⟨J t,mem_closedBall_zero_iff.mpr ((L t).trans (mem_closedBall_zero_iff.mp n)),
    A (closedBall_subset_ball q n)⟩

end Overlap

namespace Overlap

/-- A branch is recorded with its own target radius and duration. -/
public structure Lift (c : ℂ) (R : ℝ) where
  d : ℝ
  n : ℕ
  g : ℂ → ℂ
  lower : R ≤ d
  upper : d ≤ 1024*R
  branch : Chart c d n (linear d) g
  guard : ∀ k < n, d ≤ ‖(quad c)^[k] (g 0)‖

@[expose] public def Lift.key (v : Lift c R) : ℕ ×ₗ ℝ := toLex (v.n,-v.d)

@[expose] public def Lift.part (v : Lift c R) (r : ℝ) : Set ℂ :=
  v.g '' closedBall 0 r

public lemma Lift.closed (v : Lift c R) (p : r < 1) :
    IsClosed (v.part r) :=
  ((isCompact_closedBall (0:ℂ) r).image_of_continuousOn
    (v.branch.source.ana.continuousOn.mono (closedBall_subset_ball p))).isClosed

public lemma Lift.connected (v : Lift c R) (p : r < 1) :
    IsPreconnected (v.part r) :=
  (convex_closedBall _ _).isPreconnected.image _
    (v.branch.source.ana.continuousOn.mono (closedBall_subset_ball p))

end Overlap

open Overlap

public theorem Missing.priority (a : Missing c) (p : r < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R}, 0 < R → R < δ → ∀ (x y : Overlap.Lift c R),
      x.key ≤ y.key → (x.part r ∩ y.part α).Nonempty → y.part α ⊆ x.part α := by
  obtain ⟨δ,b,h⟩ := a.inside p q
  refine ⟨δ,b,?_⟩
  intro R u t x y E m
  have w := u.trans_le x.lower
  have z := u.trans_le y.lower
  rcases Prod.Lex.toLex_le_toLex.mp E with l|⟨l,k⟩
  · exact h u t l (reindex x.branch x.upper w)
      (by rw [linear_slope w]; exact x.lower) (reindex y.branch y.upper z)
      (fun j f ↦ y.lower.trans (y.guard j f)) m
  change x.n = y.n at l
  change -x.d ≤ -y.d at k
  have B := y.branch
  rw [← l] at B
  exact disk_order x.branch B z (neg_le_neg_iff.mp k) p q m

public theorem Missing.group (a : Missing c) (p : r < α) (q : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R} {U : Set ℂ} {I : Finset (Overlap.Lift c R)}, 0 < R → R < δ →
      IsPreconnected U → U.Nonempty → U ⊆ ⋃ j ∈ I, j.part r →
      ∃ i ∈ I, U ⊆ i.part α := by
  classical
  obtain ⟨δ,b,h⟩ := a.priority p q
  refine ⟨δ,b,?_⟩
  intro R U I o t P m H
  let J := I.filter fun j ↦ (U ∩ j.part r).Nonempty
  have k : U ⊆ ⋃ j ∈ J, j.part r := by
    intro u z
    obtain ⟨j,l,w⟩ := mem_iUnion₂.mp (H z)
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨l,⟨u,z,w⟩⟩,w⟩
  have e : J.Nonempty := by
    obtain ⟨x,d⟩ := m
    obtain ⟨j,l,_⟩ := mem_iUnion₂.mp (k d)
    exact ⟨j,l⟩
  obtain ⟨i,d,l⟩ := J.exists_min_image Overlap.Lift.key e
  obtain ⟨y,z⟩ := Finset.mem_filter.mp d
  refine ⟨i,y,Overlap.union (d:=Overlap.Lift.key) (I:=J) (C:=fun j ↦ j.part α)
    (fun j _ ↦ j.closed (p.trans q)) (fun j _ ↦ j.connected (p.trans q)) ?_
    (fun i _ j _ _ ↦ h o t i j) P k d l z⟩
  exact fun _ _ ↦ image_mono (closedBall_subset_closedBall p.le)

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
