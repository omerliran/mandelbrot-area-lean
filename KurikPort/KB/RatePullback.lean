module

public import KB.RateFold

/-!
# Limiting coefficients at the fold

Dividing by the common squared scale cancels the shrinking derivative.
The remaining expressions are independent of the choices of square root.
-/

@[expose] public section
noncomputable section
open Set Metric Function Filter MeasureTheory
open MLC.Quad (pull)
open scoped Topology Classical

namespace MandelbrotArea.Kurik.Rate.Phases.Landing.Cut

variable {c : ℂ} {P : Phases c} {H : P.Landing} {B : Set ℂ}
    {U : ℕ → ℂ → ℂ} {V : ℂ → ℂ} (C : H.Cut) (S : Sheet B P.clearance U V)

def scaled (i : ℕ) (z : ℂ) :=
  pull (C.branch S i) (H.S.test (C.φ i)).coeff z / (C.θ i : ℂ)^2

theorem scaled_eq {i : ℕ} (hm : MapsTo (C.input S i) B (ball 0 C.r))
    {z : ℂ} (hz : z ∈ B) :
    C.scaled S i z =
      (H.S.test (C.φ i)).coeff (C.branch S i z) *
        deriv (H.W (C.φ i)) (C.input S i z) ^ 2 / 4 * deriv (U i) z ^ 2 / U i z := by
  have hd := ((S.analytic i).differentiableAt (S.openB.mem_nhds hz)).hasDerivAt.const_mul
    (C.θ i : ℂ)
  have hw := ((H.hol (C.φ i)).differentiableAt (isOpen_ball.mem_nhds
    (ball_subset_ball C.le (hm hz)))).hasDerivAt
  have he : deriv (C.branch S i) z = _ := (hw.comp z hd).deriv
  have hne : (C.θ i : ℂ) ≠ 0 := by exact_mod_cast (C.scale i).ne'
  have hn := S.nonzero i z hz
  rw [scaled, pull, he, mul_pow, mul_pow, S.slope i hz]
  field_simp

theorem scaled_tendsto {z : ℂ} (hz : z ∈ B) :
    Tendsto (fun i => C.scaled S i z) atTop (𝓝 (H.coeffLimit V z)) := by
  have h0 := mem_ball_self (x := (0 : ℂ)) H.pos
  have hζ : Tendsto (fun i => C.input S i z) atTop (𝓝[ball 0 H.r] (0:ℂ)) := by
    rw [nhdsWithin_eq_nhds.mpr (isOpen_ball.mem_nhds h0)]
    exact C.input_zero S hz
  have h := locally_subseq H.tends C.mono
  have hb : Tendsto (fun i => C.branch S i z) atTop (𝓝 (H.V 0)) :=
    h.tendsto_comp (H.diff.continuousOn 0 h0) h0 hζ
  have hc : Tendsto (fun i => (H.S.test (C.φ i)).coeff (C.branch S i z)) atTop
      (𝓝 (H.S.q (H.V 0))) := (H.S.lim.subseq C.mono).tendsto_comp H.away hb
  have hd := (h.deriv (Eventually.of_forall fun i => H.hol (C.φ i)) isOpen_ball).tendsto_comp
    ((H.diff.deriv isOpen_ball).continuousOn 0 h0) h0 hζ
  have hsub : ball (0:ℂ) (P.clearance/4) ⊆ ball 0 P.clearance :=
    ball_subset_ball (by linarith [P.clearance_pos])
  have hv := (S.tends.deriv (Eventually.of_forall fun i => (S.diff i).mono hsub)
    isOpen_ball).tendsto_at (S.sub hz)
  have ht := ((((hc.mul (hd.pow 2)).div_const (4:ℂ)).mul (hv.pow 2)).div
    (S.tends.tendsto_at (S.sub hz)) (S.nz z hz))
  exact ht.congr' ((C.eventually_input S C.pos).mono fun i hi => (C.scaled_eq S hi hz).symm)

end MandelbrotArea.Kurik.Rate.Phases.Landing.Cut
