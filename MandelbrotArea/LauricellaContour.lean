module

public import MandelbrotArea.LauricellaGeneric
public import MandelbrotArea.LauricellaPatch
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# A regular contour arbitrarily close to the unit circle
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Polynomial
variable {T : Plane}

open Metric

public lemma continue_along (h : AnalyticOnNhd ℂ f unit) (p : x ∈ unit) (e : ∀ᶠ z in 𝓝 x, f z = 0)
    (u : y ∈ unit) : ∀ᶠ z in 𝓝 y, f z = 0 := by
  obtain ⟨r,rp,g⟩ := Metric.mem_nhds_iff.mp (h y u).eventually_analyticAt
  have a : AnalyticOnNhd ℂ f (unit ∪ ball y r) := fun _ b ↦ b.elim (h _) (fun k ↦ g k)
  have c := unit_connected.union y u (mem_ball_self rp) (convex_ball _ _).isPreconnected
  have d := a.eqOn_of_preconnected_of_eventuallyEq
    (g:=fun _ ↦ (0:ℂ)) analyticOnNhd_const c (Or.inl p) e
  filter_upwards [ball_mem_nhds y rp] with z v
  exact d (Or.inr v)

public lemma regular_around (h : AnalyticOnNhd ℂ f unit) (p : x ∈ unit)
    (e : ∀ᶠ z in 𝓝 x, plane T z (f z) = 0) (d : plane (derivative T) x (f x) ≠ 0) :
    ∃ S, Regular S f ∧ ∃ r : ℝ, 0 < r ∧ thickening r unit \ unit ⊆ S := by
  let V := {z | AnalyticAt ℂ f z ∧ plane T z (f z) = 0 ∧
    (z ∉ unit → plane (derivative T) z (f z) ≠ 0)}
  have u : unit ⊆ interior V := by
    intro y u
    apply mem_interior_iff_mem_nhds.mpr
    have a := continue_along (f:=fun z ↦ plane T z (f z)) (fun z m ↦
      plane_analytic T (h z m)) p e u
    have b : ∀ᶠ z in 𝓝[≠] y, plane (derivative T) z (f z) ≠ 0 := by
      rcases (plane_analytic (derivative T) (h y u)).eventually_eq_zero_or_eventually_ne_zero
        with v|v
      · exact False.elim (d (continue_along (f:=fun z ↦ plane (derivative T) z (f z))
          (fun z m ↦ plane_analytic _ (h z m)) u v p).self_of_nhds)
      · exact v
    filter_upwards [(h y u).eventually_analyticAt,a,eventually_nhdsWithin_iff.mp b]
      with z hz az bz
    exact ⟨hz,az,fun q ↦ bz (show z ≠ y from fun j ↦ q (j.symm ▸ u))⟩
  obtain ⟨r,rp,m⟩ := (show IsCompact unit from isCompact_sphere _ _).exists_thickening_subset_open
    isOpen_interior u
  refine ⟨interior V \ unit,?_,r,rp,fun _ v ↦ ⟨m v.1,v.2⟩⟩
  exact of_plane (T:=T) (isOpen_interior.sdiff isClosed_sphere)
    (fun _ v ↦ (interior_subset v.1).1.continuousAt)
    (fun _ v ↦ (interior_subset v.1).2.1) (fun _ v ↦ (interior_subset v.1).2.2 v.2)

public lemma distance_circle (r t : ℝ) :
    dist (circleMap 0 r t) (circleMap 0 1 t) = |r-1| := by
  rw [dist_eq_norm,circleMap_zero,circleMap_zero,← sub_mul,norm_mul,
    Complex.norm_exp_ofReal_mul_I,mul_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

public theorem regular_integral (p : AnalyticOnNhd ℂ f unit)
    (h : AnalyticOnNhd ℂ (integrand f) unit)
    (a : ∀ x ∈ unit, IsAlgebraic (Base x) (f x))
    (b : ∀ x ∈ unit, IsAlgebraic (Base x) (reflect f x))
    {R : ℝ} (hR : 1 < R) :
    ∃ r : ℝ, 1 < r ∧ r < R ∧ (∮ z in C(0,r), integrand f z) ∈ constants := by
  obtain ⟨x,hx,T,e,d⟩ := pick_plane p h a b
  obtain ⟨S,w,δ,v,k⟩ := regular_around h hx e d
  obtain ⟨q,u,t⟩ := exists_rat_btwn (lt_min hR (lt_add_of_pos_right 1 v))
  obtain ⟨t,l⟩ := lt_min_iff.mp t
  refine ⟨q,u,t,w.circle (by rw [Complex.ofReal_ratCast]; exact rat_mem q) ?_⟩
  intro z
  apply k
  constructor
  · refine mem_thickening_iff.mpr ⟨circleMap 0 1 z,by simp [unit],?_⟩
    rw [distance_circle,abs_of_pos (sub_pos.mpr u)]
    linarith
  · have qp := zero_lt_one.trans u
    simpa [unit,abs_of_pos qp] using u.ne'

end
end MandelbrotArea.Lauricella
