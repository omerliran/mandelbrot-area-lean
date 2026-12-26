module

public import MandelbrotArea.StationaryTotal
public import MandelbrotArea.StationaryPath
public import MandelbrotArea.LittleFilled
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

/-!
# Analytic inverse paths for the invariant differential
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ}

/-- The input chart is kept explicit so that the inverse equations can
be compared at any spatial scale. -/
public structure Inverse (c : ℂ) (m : ℕ) (f g : ℂ → ℂ) (V : Set ℂ) : Prop where
  op : IsOpen V
  inj : InjOn f V
  ana : AnalyticOnNhd ℂ g V
  endpt : ∀ w ∈ V, point c (g w) m = f w

/-- At depth zero we have the input chart, and at the last depth the
inverse. Adjacent nodes are related by the given quadratic map. -/
@[expose] public def node (c : ℂ) (m : ℕ) (g : ℂ → ℂ) (j : ℕ) (w : ℂ) :=
  point c (g w) (m-j)

/-- The coefficient of a quadratic differential in a new chart. -/
@[expose] public def pull (Q g : ℂ → ℂ) (w : ℂ) := deriv g w ^ 2 * Q (g w)

/-- Multiplicity among the images charged by the source-plane loss.
Here the last node counts and the initial chart does not. -/
@[expose] public def Multiplicity (c : ℂ) (m : ℕ) (g : ℂ → ℂ) (K : Set ℂ) (N : ℕ) :=
  ∀ y, ((Finset.range m).filter fun j ↦ y ∈ node c m g (j+1) '' K).card ≤ N

@[expose] public def cost (Q : ℂ → ℂ) (c : ℂ) (m : ℕ) (g : ℂ → ℂ) (w : ℂ) : ℝ :=
  pathCost Q (fun j ↦ node c m g j w) (fun j ↦ deriv (node c m g j) w) m

/-- The pointwise equation is used only where the target is away from
the orbit. -/
public structure Invariant (c z : ℂ) (p : ℕ) (Q : ℂ → ℂ) : Prop where
  periodic : point c z p = z
  pos : 0 < p
  away : ∀ x, (∀ i < p, x ≠ point c z i) → (∀ i < p, -x ≠ point c z i) →
    Q x + Q (-x) = (2*x)^2 * Q (quad c x)
  cont : ∀ x, (∀ i < p, x ≠ point c z i) → ContinuousAt Q x
  int : Integrable (loss Q)

/-- The differential exists with a global loss which vanishes with the
multiplier excess. -/
public theorem invariant (e : ExactMark c z (n+1)) (h : 1 < ‖mulAt c z (n+1)‖)
    (s : ¬ Bijective (fderiv ℂ (cycleSystem n) (c,z))) :
    ∃ b : ℕ → ℂ, b (n+1) = b 0 ∧
      (∀ i < n+1, b i = 2*point c z i*b (i+1) + 1/point c z i) ∧
      let Q := differential (n+1) (point c z) b
      Invariant c z (n+1) Q ∧ (∫ x, loss Q x) ≤ 4*π*(‖mulAt c z (n+1)‖^4-1) := by
  obtain ⟨b,close,step,zero,_,it,lim⟩ := witness e h s
  exact ⟨b,close,step,⟨e.1,Nat.succ_pos _,fun _ ↦
    transfer_at e.1 (norm_pos_iff.mp (one_pos.trans h)) close step zero,
      fun _ ↦ continuous b,it⟩,lim⟩

public lemma node_step (c : ℂ) (g : ℂ → ℂ) (j : ℕ) (l : j < m) (w : ℂ) :
    node c m g j w = quad c (node c m g (j+1) w) := by
  unfold node
  rw [show m-j = m-(j+1)+1 by omega,point_step]

@[simp] public lemma node_last (c : ℂ) (m : ℕ) (g : ℂ → ℂ) :
    node c m g m = g := by ext w; simp [node,point]

namespace Inverse
variable (u : Inverse c m f g V)
include u

public theorem base : EqOn (node c m g 0) f V := fun _ h ↦ u.endpt _ h

public lemma analytic (j : ℕ) : AnalyticOnNhd ℂ (node c m g j) V :=
  fun w h ↦ (Renorm.iterate_entire c _ _ (mem_univ _)).comp (u.ana w h)

public lemma iterate (l : j ≤ m) (h : w ∈ V) :
    point c (node c m g j w) j = f w := by
  rw [← u.endpt _ h]
  unfold node point
  rw [← iterate_add_apply,Nat.add_sub_of_le l]

public lemma injective (l : j ≤ m) : InjOn (node c m g j) V := by
  intro a ha b hb d
  exact u.inj ha hb (by rw [← u.iterate l ha,← u.iterate l hb,d])

public lemma nonzero (l : j < m) (h : w ∈ V) : node c m g (j+1) w ≠ 0 := by
  have k := (u.injective l.le).deriv_ne_zero u.op h (u.analytic _ _ h)
  have v := (quad_deriv c _).comp w (u.analytic (j+1) w h).differentiableAt.hasDerivAt
  have d : HasDerivAt (node c m g j) _ w := v.congr_of_eventuallyEq
    (Eventually.of_forall (node_step _ _ j l))
  intro e
  apply k
  rw [d.deriv,e,mul_zero,zero_mul]

public lemma input : AnalyticOnNhd ℂ f V := by
  intro w h
  exact (u.analytic 0 w h).congr (u.op.eventually_mem h |>.mono fun _ m ↦ u.base m)

public lemma avoids (eq : Invariant c z p Q) (l : j ≤ m) (h : w ∈ V)
    (a : ∀ i < p, f w ≠ point c z i) (i : ℕ) (_hi : i < p) :
    node c m g j w ≠ point c z i := by
  intro k
  apply a ((j+i)%p) (Nat.mod_lt _ eq.pos)
  rw [← u.iterate l h,k]
  have b : IsPeriodicPt (quad c) p z := eq.periodic
  unfold point
  rw [← iterate_add_apply,b.iterate_mod_apply]

public theorem path (eq : Invariant c z p Q) (h : w ∈ V)
    (a : ∀ i < p, f w ≠ point c z i) :
    PullPath c Q m (fun j ↦ node c m g j w) (fun j ↦ deriv (node c m g j) w) := by
  refine ⟨fun j l ↦ node_step _ _ j l _,?_,?_⟩
  · intro j l
    have v := (quad_deriv c _).comp w (u.analytic (j+1) w h).differentiableAt.hasDerivAt
    exact (v.congr_of_eventuallyEq (Eventually.of_forall (node_step c g j l))).deriv
  intro j l
  rw [node_step c g j l]
  apply eq.away _ (u.avoids eq l h a)
  intro i v e
  have d : point c z (i+1) = node c m g j w := by
    rw [point_step,← e,node_step c g j l,quad,quad,neg_sq]
  have b : IsPeriodicPt (quad c) p z := eq.periodic
  exact u.avoids eq l.le h a _ (Nat.mod_lt (i+1) eq.pos)
    (d.symm.trans (b.iterate_mod_apply (i+1)).symm)

end Inverse

end
end MandelbrotArea.Periods.Stationary
