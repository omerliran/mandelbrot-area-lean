module

public import MandelbrotArea.StationaryBranch
public import MandelbrotArea.StationaryIntegral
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
# Integral comparison for one and two inverse branches
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a x y w : ℂ} {M R S r d t ε δ : ℝ} {n p q m k i j : ℕ}
  {K T A B : Set ℂ} {b : ℕ → ℂ} {Q : ℂ → ℂ}
variable {f g G F : ℂ → ℂ} {V W : Set ℂ} {N : ℕ}

/-- Absolute mass of a pulled-back differential on a compact patch. -/
@[expose] public def mass (Q g : ℂ → ℂ) (K : Set ℂ) :=
  ∫ w in K, ‖pull Q g w‖

/-- The absolute error in transporting the differential between charts. -/
@[expose] public def error (Q f g : ℂ → ℂ) (K : Set ℂ) :=
  ∫ w in K, ‖pull Q f w - pull Q g w‖

namespace Inverse
variable (u : Inverse c m f g V)
include u

public lemma value_base (Q : ℂ → ℂ) (h : w ∈ V) :
    pathValue Q (fun j ↦ node c m g j w) (fun j ↦ deriv (node c m g j) w) 0 =
      pull Q f w := by
  simp only [pathValue,pull,u.base h,u.base.deriv u.op h]

omit u in
public lemma value_last (Q : ℂ → ℂ) (w : ℂ) :
    pathValue Q (fun j ↦ node c m g j w) (fun j ↦ deriv (node c m g j) w) m =
      pull Q g w := by simp only [pathValue,pull,node_last]

public theorem compare (eq : Invariant c z p Q) (h : w ∈ V)
    (a : ∀ i < p, f w ≠ point c z i) (l : j ≤ m) :
    ‖pull Q g w‖ + ‖pull Q f w - pull Q (node c m g j) w‖ ≤
      ‖pull Q f w‖ + cost Q c m g w := by
  have d := (u.path eq h a).partial_le l
  rw [value_last (g := g),u.value_base Q h] at d
  exact d

public theorem compare_two (v : Inverse c m f G V) (eq : Invariant c z p Q)
    (h : w ∈ V) (a : ∀ i < p, f w ≠ point c z i) (dis : g w ≠ G w) :
    ‖pull Q g w‖ + ‖pull Q G w‖ ≤ ‖pull Q f w‖ + cost Q c m g w + cost Q c m G w := by
  have d := (u.path eq h a).two (v.path eq h a) ((u.base h).trans (v.base h).symm)
    ((u.base.deriv u.op h).trans (v.base.deriv v.op h).symm)
    (by simpa only [node_last] using dis) (fun _ l ↦ u.nonzero l h)
  rw [value_last (g := g),value_last (g := G),u.value_base Q h] at d
  exact d

public theorem cost_integral (eq : Invariant c z p Q) (k : IsCompact K)
    (sub : K ⊆ V) (ov : Multiplicity c m g K N) :
    IntegrableOn (cost Q c m g) K ∧ (∫ w in K, cost Q c m g w) ≤ (N:ℝ) * ∫ x, loss Q x :=
  overlap_integral (x := fun j ↦ node c m g (j+1)) k eq.int (loss_nn Q)
    (fun j _ ↦ (u.analytic (j+1)).mono sub)
    (fun _ l ↦ (u.injective l).mono sub) ov

public theorem node_integrable (eq : Invariant c z p Q) (k : IsCompact K)
    (sub : K ⊆ V) (a : ∀ w ∈ K, ∀ i < p, f w ≠ point c z i) (l : j ≤ m) :
    IntegrableOn (pull Q (node c m g j)) K := by
  refine ContinuousOn.integrableOn_compact k ?_
  intro w t
  have d := (u.analytic j w (sub t))
  have b := (eq.cont _ (u.avoids eq l (sub t) (a _ t))).comp d.continuousAt
  exact (((d.deriv.continuousAt).pow 2).mul b).continuousWithinAt

public lemma integrable (eq : Invariant c z p Q) (k : IsCompact K)
    (sub : K ⊆ V) (a : ∀ w ∈ K, ∀ i < p, f w ≠ point c z i) :
    IntegrableOn (pull Q f) K ∧ IntegrableOn (pull Q g) K := by
  have v := u.node_integrable eq k sub a le_rfl
  rw [node_last] at v
  refine ⟨ContinuousOn.integrableOn_compact k ?_,v⟩
  intro w t
  have d := u.input w (sub t)
  exact ((d.deriv.continuousAt.pow 2).mul
    ((eq.cont _ (a _ t)).comp d.continuousAt)).continuousWithinAt

/-- The loss in an arbitrary initial segment can be charged to the
difference in endpoint masses plus a multiple of the total defect. -/
public theorem initial (eq : Invariant c z p Q) (k : IsCompact K)
    (sub : K ⊆ V) (a : ∀ w ∈ K, ∀ i < p, f w ≠ point c z i)
    (ov : Multiplicity c m g K N) (l : j ≤ m) :
    mass Q g K + error Q f (node c m g j) K ≤ mass Q f K + (N:ℝ) * ∫ x, loss Q x := by
  obtain ⟨i,d⟩ := u.integrable eq k sub a
  have b : IntegrableOn (fun y ↦ ‖pull Q f y - pull Q (node c m g j) y‖) K :=
    (i.sub (u.node_integrable eq k sub a l)).norm
  obtain ⟨e,gap⟩ := u.cost_integral eq k sub ov
  have s := setIntegral_mono_on (d.norm.add b) (i.norm.add e) k.measurableSet
    (fun w h ↦ u.compare eq (sub h) (a w h) l)
  simp only [Pi.add_apply] at s
  rw [integral_add d.norm b,integral_add i.norm e] at s
  exact s.trans (add_le_add le_rfl gap)

/-- Defect inequality for one inverse branch. -/
public theorem one (eq : Invariant c z p Q) (k : IsCompact K)
    (sub : K ⊆ V) (a : ∀ w ∈ K, ∀ i < p, f w ≠ point c z i)
    (ov : Multiplicity c m g K N) :
    mass Q g K + error Q f g K ≤ mass Q f K + (N:ℝ) * ∫ x, loss Q x := by
  simpa only [node_last] using u.initial eq k sub a ov le_rfl

/-- Two distinct inverses must share the available input mass. -/
public theorem two {L : ℕ} (v : Inverse c m f G V) (eq : Invariant c z p Q)
    (k : IsCompact K) (sub : K ⊆ V) (a : ∀ w ∈ K, ∀ i < p, f w ≠ point c z i)
    (ov : Multiplicity c m g K N) (ov' : Multiplicity c m G K L)
    (dis : ∀ w ∈ K, g w ≠ G w) :
    mass Q g K + mass Q G K ≤ mass Q f K + ((N:ℝ)+L) * ∫ x, loss Q x := by
  obtain ⟨i,d⟩ := u.integrable eq k sub a
  have t := (v.integrable eq k sub a).2
  obtain ⟨e,gap⟩ := u.cost_integral eq k sub ov
  obtain ⟨e',gap'⟩ := v.cost_integral eq k sub ov'
  have fi : IntegrableOn (fun y ↦ ‖pull Q f y‖ + cost Q c m g y) K := i.norm.add e
  have s := setIntegral_mono_on (d.norm.add t.norm) (fi.add e') k.measurableSet
    (fun w h ↦ u.compare_two v eq (sub h) (a w h) (dis w h))
  simp only [Pi.add_apply] at s
  rw [integral_add d.norm t.norm,integral_add fi e',integral_add i.norm e] at s
  rw [add_mul,← add_assoc]
  exact s.trans (add_le_add (add_le_add le_rfl gap) gap')

end Inverse

end
end MandelbrotArea.Periods.Stationary
