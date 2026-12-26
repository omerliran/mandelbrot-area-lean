module

public import MandelbrotArea.StationaryTravel
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Composition of affine limits of returning iterates

Reduction of a sum of two labels modulo the period preserves the center
exactly. It removes at most one multiplier from the initial derivative.
That factor tends to one even if the sum crosses the period intermittently.
-/

open Filter Function
open scoped Topology

namespace MandelbrotArea.Periods.Stationary.Focus.Track

private lemma slope_sum (S : Focus) (k j : ℕ) :
    S.d (k+j) = deriv (S.G k) (S.G j 0) * S.d j := by
  rw [← S.G_deriv (k+j), S.G_mul, deriv_comp _ (S.G_entire k _) (S.G_entire j _),
    S.G_deriv]

private lemma slope_mod (S : Focus) {k j : ℕ} (hk : k < S.p) (hj : j < S.p) :
    S.d (k+j) / (if k+j < S.p then 1 else S.μ) = S.d ((k+j)%S.p) := by
  split_ifs with small
  · rw [Nat.mod_eq_of_lt small, div_one]
  have cut := le_of_not_gt small
  have wrap : (k+j)%S.p + S.p = k+j := by
    rw [Nat.mod_eq_sub_mod cut, Nat.mod_eq_of_lt (by omega : k+j-S.p < S.p),
      Nat.sub_add_cancel cut]
  have d := slope_sum S ((k+j)%S.p) S.p
  have fixed : S.G S.p 0 = 0 := S.G_last
  rw [wrap, fixed, S.G_deriv, S.d_last] at d
  rw [d, mul_div_cancel_right₀ _ (norm_pos_iff.mp (zero_lt_one.trans S.lo))]

variable {ι : Type} {A : ι → Focus} {U : Ultrafilter ι} {k j : ι → ℕ} {a b c d : ℂ}
    (mu : Tendsto (fun i ↦ ‖(A i).μ‖) (U : Filter ι) (𝓝 1))
    (t : Track A (U : Filter ι) k a b) (v : Track A (U : Filter ι) j c d)
include mu t v

/-- The sum of labels modulo the period realizes the composed affine map. -/
public theorem compose : ∃ r, Track A (U : Filter ι) r (a+b*c) (b*d) := by
  obtain ⟨center,slope⟩ := t.travel mu v.start
  refine ⟨fun i ↦ (k i+j i)%(A i).p, Eventually.of_forall (fun i ↦ Nat.mod_lt _ (A i).pos),
    center.congr (fun i ↦ ?_), ?_⟩
  · change ((A i).G (k i) ∘ (A i).G (j i)) 0 = (A i).G ((k i+j i)%(A i).p) 0
    rw [← (A i).G_mul, (A i).G_zero, (A i).G_zero, Nat.add_mod_mod]
  have raw : Tendsto (fun i ↦ (A i).d (k i+j i)) (U : Filter ι) (𝓝 (b*d)) :=
    (slope.mul v.slope).congr fun i ↦ (slope_sum (A i) (k i) (j i)).symm
  have factor : Tendsto (fun i ↦ if k i+j i < (A i).p then 1 else (A i).μ)
      (U : Filter ι) (𝓝 1) :=
    Tendsto.if' tendsto_const_nhds (Sample.complex_limit (A := fun i ↦ (A i).toSample) mu)
  have reduced := raw.div factor one_ne_zero
  rw [div_one] at reduced
  refine reduced.congr' ?_
  filter_upwards [t.lt, v.lt] with i hi hj
  exact slope_mod (A i) hi hj

/-- The two orders of composition have the same value at zero, since
the underlying maps are iterates of the same polynomial. -/
public theorem commute : a+b*c = c+d*a := by
  refine tendsto_nhds_unique_of_eventuallyEq (t.travel mu v.start).1 (v.travel mu t.start).1
    (Eventually.of_forall fun i ↦ ?_)
  change ((A i).G (k i) ∘ (A i).G (j i)) 0 = ((A i).G (j i) ∘ (A i).G (k i)) 0
  rw [← (A i).G_mul, ← (A i).G_mul, Nat.add_comm]

end MandelbrotArea.Periods.Stationary.Focus.Track
