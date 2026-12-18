module

public import MandelbrotArea.Interpolated
public import MandelbrotArea.TentDensity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary primitives with an unresolved endpoint

An explicit antiderivative exists on the positive half-line. The
challenge for a finite scalar evaluation is its value at infinity.
The expression grammar excludes limits, sums, integrals, derivatives
and arbitrary real constants.
-/

open Set Filter Function MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.ArithmeticTerm
noncomputable section

@[expose] public def normalized (B : ℝ → ℝ) (x : ℝ) :=
  B x / Real.exp (x*Real.log 4)

public theorem Elementary.normalized_of {B} (h : Elementary B) : Elementary (normalized B) :=
  h.div (input.mul (four.log (by intro; norm_num))).exp (fun _ ↦ Real.exp_pos _)

variable {B F : ℝ → ℝ} {f : ℕ → ℕ} {S : ℝ}

private lemma normalized_nat (e : ∀ n : ℕ, B n = (best f n : ℝ)) (n : ℕ) :
    normalized B n = mass (best f) n := by
  rw [normalized,e,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 4)]
  rfl

public lemma extra_eq (f : ℕ → ℕ) (n : ℕ) :
    jump (extra f) n = mass (best f) (n+1) - mass (best f) n := by
  rw [jump,extra,Nat.cast_sub (best_step f n),mass,mass]
  push_cast
  rw [pow_succ]
  field_simp

open intervalIntegral

private lemma complete (a : Elementary F) (v : ∀ n : ℕ, F n = (extra f n : ℝ)) (n : ℕ) :
    (∫ t in (0:ℝ)..n, density F t) = mass (best f) n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have c (x y : ℝ) := a.density_of.continuous.intervalIntegrable (μ := volume) x y
    rw [Nat.cast_succ,← integral_add_adjacent_intervals (c 0 n) (c _ _),ih,
      integral_of_le (by linarith),cell_mass v,extra_eq]
    ring

private lemma subcell (v : ∀ n : ℕ, F n = (extra f n : ℝ)) (n : ℕ)
    {u : ℝ} (l : 0 ≤ u) (r : u ≤ 1) :
    (∫ t in (n:ℝ)..n+u, density F t) = jump (extra f) n * transition u := by
  have k : EqOn (density F) (fun x ↦ jump (extra f) n * weight x) (Ioc n (n+u)) :=
    fun _ h ↦ scale v n h.1.le (h.2.trans (by linarith))
  rw [integral_of_le (by linarith),setIntegral_congr_fun measurableSet_Ioc k,
    MeasureTheory.integral_const_mul,transition_integral n l r]

public theorem primitive_eq (a : Elementary F) (v : ∀ n : ℕ, F n = (extra f n : ℝ))
    (e : ∀ n : ℕ, B n = (best f n : ℝ)) {x : ℝ} (p : 0 ≤ x) :
    interp (normalized B) x = ∫ t in (0:ℝ)..x, density F t := by
  let n := ⌊x⌋₊
  have h : ⌊x⌋₊ = n := rfl
  have l := Nat.floor_le p
  have r := Nat.lt_floor_add_one x
  rw [h] at l r
  have c (y z : ℝ) := a.density_of.continuous.intervalIntegrable (μ := volume) y z
  have ll : 0 ≤ x-n := by linarith
  have rr : x-n ≤ 1 := by linarith
  have u := interp_eq (normalized B) n ll rr
  have w := subcell v n ll rr
  rw [add_sub_cancel] at u w
  rw [u,← integral_add_adjacent_intervals (c 0 n) (c _ _),complete a v,w,extra_eq,
    normalized_nat e,← Nat.cast_succ,normalized_nat e]

/-- A monotone elementary primitive, with a certified improper integral. -/
@[expose] public def EndValue (S : ℝ) (p g : ℝ → ℝ) :=
  Represents S g ∧ Elementary p ∧ p 0 = 0 ∧ MonotoneOn p (Ici 0) ∧
    (∀ x > 0, HasDerivAt p (g x) x) ∧ Tendsto p atTop (𝓝 S)

public theorem endpoint (a : Elementary F) (b : Elementary B)
    (v : ∀ n : ℕ, F n = (extra f n : ℝ)) (e : ∀ n : ℕ, B n = (best f n : ℝ))
    (h : HasSum (jump (extra f)) S) :
    EndValue S (interp (normalized B)) (density F) := by
  have t := represents a v h
  have u {x : ℝ} (p : 0 ≤ x) := primitive_eq a v e p
  have c := a.density_of.continuous
  refine ⟨t,b.normalized_of.interp_of,by rw [u le_rfl,integral_same],?_,?_,?_⟩
  · intro x hx y hy l
    rw [u hx,u hy]
    exact integral_mono_interval le_rfl hx l (Eventually.of_forall (density_nonneg F))
      (c.intervalIntegrable _ _)
  · intro x hx
    apply (integral_hasDerivAt_right (c.intervalIntegrable 0 x)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with y hy using u (le_of_lt hy)
  · have d := intervalIntegral_tendsto_integral_Ioi 0 t.2.2.2.1
      (show Tendsto (fun x : ℝ ↦ x) atTop atTop from tendsto_id)
    rw [t.2.2.2.2] at d
    exact d.congr' ((eventually_ge_atTop (0:ℝ)).mono fun _ hx ↦ (u hx).symm)

public theorem elementary_endpoint (a : MapsRows f) (h : HasSum (jump (extra f)) S) :
    ∃ p g, EndValue S p g := by
  obtain ⟨_,b,e⟩ := (best_term a).eliminate.realize
  obtain ⟨_,k,v⟩ := (extra_term a).eliminate.realize
  exact ⟨_,_,endpoint k b v e h⟩

end
end MandelbrotArea.ArithmeticTerm
