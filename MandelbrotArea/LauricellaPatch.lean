module

public import MandelbrotArea.LauricellaLocal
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
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.NumberTheory.Niven
public import Mathlib.Topology.Connected.Clopen

/-!
# Patching integral values through a dense set
-/

open Function Filter Set
open scoped Topology Real BigOperators ComplexConjugate

namespace MandelbrotArea.Lauricella
noncomputable section

variable {ι : Type} [Fintype ι] {b a : ι → ℕ} {c : ι → ℂ} {u v z w : ℂ} {k m n h : ℕ}

variable {S : Set ℂ} {f g : ℂ → ℂ} {P Q : ℂ → ℂ → ℂ → ℂ} {x y : ℂ}

variable {H B : ℂ → ℂ → ℂ → ℂ} {C : ι → ℂ → ℂ}

open Metric MeasureTheory

/-- Local increments in the ring are sufficient even when we only have them on
a dense set of endpoints. No topological closure of the ring is used. -/
public theorem patch {D : Set ℝ} {F : ℝ → ℂ} (dense : Dense D) (hf : Continuous F)
    (p : ∀ t : ℝ, ∃ s ∈ 𝓝 t, ∀ a ∈ s, ∀ b ∈ s, a ∈ D → b ∈ D →
      (∫ u in a..b, F u) ∈ constants)
    {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) : (∫ u in x..y, F u) ∈ constants := by
  let R := fun x y : ℝ ↦ ∃ s ∈ 𝓝 x, ∃ t ∈ 𝓝 y, ∀ a ∈ s, ∀ b ∈ t,
    a ∈ D → b ∈ D → (∫ u in a..b, F u) ∈ constants
  have loc (x) : ∀ᶠ y in 𝓝 x, R x y ∧ R y x := by
    obtain ⟨s,h,g⟩ := p x
    filter_upwards [eventually_eventually_nhds.mpr h] with y u
    exact ⟨⟨s,h,s,u,g⟩,⟨s,u,s,h,g⟩⟩
  have tr : IsTrans ℝ R := by
    constructor
    rintro x y z ⟨s,h,t,k,g⟩ ⟨u,l,v,m,e⟩
    obtain ⟨c,hc,ct,cu⟩ := dense.inter_nhds_nonempty (inter_mem k l)
    refine ⟨s,h,v,m,?_⟩
    intro a ha b hb da db
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a c)
      (hf.intervalIntegrable c b)]
    exact constants.add_mem (g a ha c ct da hc) (e c cu b hb hc db)
  obtain ⟨s,h,t,k,g⟩ := PreconnectedSpace.induction₂' R loc tr x y
  exact g x (mem_of_mem_nhds h) y (mem_of_mem_nhds k) hx hy

public theorem patch_path {γ : ℝ → ℂ} (d : Differentiable ℝ γ)
    (c : Continuous (deriv γ)) (a : Continuous (f ∘ γ))
    (dense : Dense {t | γ t ∈ K}) (p : ∀ t, LocalForm f (γ t))
    {x y : ℝ} (hx : γ x ∈ K) (hy : γ y ∈ K) :
    (∫ u in x..y, deriv γ u • f (γ u)) ∈ constants := by
  have h := c.smul a
  apply patch dense h _ hx hy
  intro t
  obtain ⟨s,G,op,e,m,q⟩ := p t
  obtain ⟨r,rp,u⟩ := Metric.mem_nhds_iff.mp (d.continuous.continuousAt (op.mem_nhds e))
  refine ⟨ball t r, ball_mem_nhds _ rp,?_⟩
  intro b hb l hl db dl
  have k : uIcc b l ⊆ ball t r := (convex_ball t r).ordConnected.uIcc_subset hb hl
  change (∫ u in b..l, deriv γ u • f (γ u)) ∈ constants
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=G ∘ γ)
    (fun x hx ↦ (m _ (u (k hx))).scomp x (d x).hasDerivAt) (h.intervalIntegrable b l)]
  exact constants.sub_mem (q _ (u hl) dl) (q _ (u hb) db)

public lemma circle_alg {r : ℝ} (e : (r:ℂ) ∈ K) (q : ℚ) :
    circleMap 0 r (q * π) ∈ K := by
  rw [circleMap_zero,Complex.ofReal_mul,Complex.ofReal_ratCast]
  apply K.mul_mem e
  apply mem_algebraicClosure_iff'.mpr
  apply IsIntegral.of_pow (Nat.mul_pos zero_lt_two q.den_pos)
  rw [Complex.exp_rat_mul_pi_mul_I_pow_two_mul_den]
  exact isIntegral_one

public lemma circle_dense {r : ℝ} (e : (r:ℂ) ∈ K) : Dense {t | circleMap 0 r t ∈ K} := by
  have g : Surjective (fun x : ℝ ↦ x * π) :=
    fun y ↦ ⟨y/π,div_mul_cancel₀ y Real.pi_ne_zero⟩
  have q : DenseRange (fun x : ℚ ↦ (x:ℝ)) := Rat.denseRange_cast
  refine Dense.mono ?_ (g.denseRange.comp q (continuous_id.mul continuous_const))
  rintro _ ⟨t,rfl⟩
  exact circle_alg e t

public theorem Regular.circle {r : ℝ} (p : Regular S f) (e : (r:ℂ) ∈ K)
    (h : ∀ t, circleMap 0 r t ∈ S) :
    (∮ z in C(0,r), f z) ∈ constants := by
  have d := differentiable_circleMap 0 r
  have g : Continuous (deriv (circleMap 0 r)) := by
    simp_rw [funext (deriv_circleMap 0 r)]
    exact d.continuous.mul continuous_const
  have c : Continuous (f ∘ circleMap 0 r) :=
    continuous_iff_continuousAt.mpr fun t ↦ (p.2.1 _ (h t)).1.comp d.continuous.continuousAt
  exact patch_path d g c (circle_dense e) (fun t ↦ p.localForm (h t))
    (by simpa using circle_alg e 0) (by simpa using circle_alg e 2)

end
end MandelbrotArea.Lauricella
