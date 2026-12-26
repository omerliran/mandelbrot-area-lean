module

public import MandelbrotArea.FollowTipMotion
public import MandelbrotArea.FollowTipFixed
public import MandelbrotArea.FollowTipPreimage
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp


public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Classifying full inverse paths by their sheet and their lifted ends
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Renorm.Coverage.Surface
noncomputable section
open MandelbrotArea.Periods.Parapuzzle
open scoped ComplexConjugate unitInterval
open MandelbrotArea.Periods.Renorm.Coverage.Windows
variable {Idx : Type} {S : Layout Idx} {i k : Idx} {X Y : Side S} {r : ℝ}
  {m j : ℕ} {x y z a b : ℂ} {P : ℂ ≃ₜ ℂ} {G Q R : ℂ → ℂ}
  {M U V : Set ℂ} {γ η ρ τ ξ : C(I,ℂ)}
  {a' b' : ℂ} {α β : C(I,ℂ)} {F : I × I → ℂ} {s t : I}

/-- To compare marked paths over a moving middle, it suffices
to know that the tip determines the class of each cap. The cap
neighborhoods themselves need not be disks. -/
public theorem CapJoin.follow (h : CapJoin M U V a b γ η ρ)
    (k : CapJoin M U V a' b' α ξ β) (u : OnlyTips M U) (v : OnlyTips M V)
    (i : a ∈ M) (l : b ∈ M) (i' : a' ∈ M) (l' : b' ∈ M)
    (c : TipSquare Mᶜ U V η ξ F) : Same M h.path k.path := by
  obtain ⟨A,B,t,q⟩ := c.motion h
  exact (h.tips (t 0) u v i l i l (ContinuousMap.ext fun s => (c.start s).symm)).trans
    (q.trans ((t 1).tips k u v i l i' l' (ContinuousMap.ext c.finish)))

/-- Common sheets and a common ordered pair suffice. -/
public theorem CapWitness.tips_same
    (h : CapWitness M U V a b G X Y r τ)
    (k : CapWitness M U V a' b' G X Y r ξ)
    (u : OnlyTips M U) (v : OnlyTips M V)
    (i : a ∈ M) (l : b ∈ M) (i' : a' ∈ M) (l' : b' ∈ M)
    (c : ContinuousOn G disk) (m : ∀ z ∈ disk, G z ∉ M)
    (p : MapsTo G (X.lowBand r) U) (q : MapsTo G (Y.lowBand r) V)
    (d : r ≤ 1) : Same M τ ξ := by
  obtain ⟨γ,η,ρ,w,h₀,j₀,s₀,e₀⟩ := h
  obtain ⟨γ',η',ρ',w',h₁,j₁,s₁,e₁⟩ := k
  obtain ⟨A,kA⟩ := j₀.joined j₁ d
  have t (z : I) : LowTips X Y r (A z) := kA z
  have n : Continuous (fun z : I × I => A z.1 z.2) :=
    continuous_eval.comp ((A.continuous.comp continuous_fst).prodMk continuous_snd)
  have f : TipSquare Mᶜ U V η η' (fun z => G (A z.1 z.2)) := by
    refine ⟨c.comp_continuous n (fun z => (t z.1).inside z.2),
      ?_,?_,fun z => p (t z).left,fun z => q (t z).right,
      fun z => m _ ((t z.1).inside z.2)⟩
    · intro z
      rw [A.source,s₀]
    intro z
    rw [A.target,s₁]
  exact e₀.trans ((h₀.follow h₁ u v i l i' l' f).trans e₁.symm)

public theorem FullClass.fixed
    (h : FullClass (P ∘ quad x)^[j] G X Y r τ) (k : FullClass (P ∘ quad x)^[j] G X Y r ξ)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2) (c : Cycles m x P) (pos : 0 < m)
    (e : S.marks = labels m x) :
    Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ := by
  obtain ⟨i,l,w,u,t⟩ := h.caps
  obtain ⟨i',l',w',u',t'⟩ := k.caps
  have z := w.unique w'
  have y := u.unique u'
  subst i' l'
  refine t.tips_same t' (Layout.only_tips d c pos e i p q j)
    (Layout.only_tips d c pos e l p q j) h.first h.last k.first k.last a.cont
    (fun _ v => a.avoids v) ?_ ?_ (q.le.trans (half_lt_self one_pos).le)
  · intro z hz
    rw [mem_preimage,a.over z hz.1]
    exact Side.in_pool w hz
  intro z hz
  rw [mem_preimage,a.over z hz.1]
  exact Side.in_pool u hz

/-- Before filling, the marked class is exactly the simultaneous
deck class of the ordered pair and the physical sheet. -/
public theorem FullClass.same_iff [Fintype Idx] {X' Y' : Side S} {s : ℝ}
    (h : FullClass (P ∘ quad x)^[j] G X Y r τ)
    (k : FullClass (P ∘ quad x)^[j] R X' Y' s ξ)
    (a : PhysicalSheet S (P ∘ quad x)^[j] G) (b : PhysicalSheet S (P ∘ quad x)^[j] R)
    (d : Pairwise (fun i j => Disjoint (S.island i) (S.island j)))
    (p : 0 < r) (q : r < 1/2) (u : s < 1/2)
    (c : Cycles m x P) (pos : 0 < m) (e : S.marks = labels m x) :
    Same ((P ∘ quad x)^[j] ⁻¹' S.marks) τ ξ ↔ SheetMatch G R X Y X' Y' := by
  refine ⟨h.compare k a b d p q.le u.le c pos e,?_⟩
  rintro ⟨g,D,l,n,v⟩
  have w := k.move D v
  rw [l,n] at w
  exact (h.mono (le_max_left r s)).fixed (w.mono (le_max_right r s))
    a d (lt_max_of_lt_left p) (max_lt q u) c pos e

end
end MandelbrotArea.Periods.Renorm.Coverage.Surface
