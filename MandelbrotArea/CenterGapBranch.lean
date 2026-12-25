module

public import MandelbrotArea.DiskPullbacks
public import MandelbrotArea.DiskPropagation
public import MandelbrotArea.IntegralCycles
public import MandelbrotArea.MultiplierArea
public import MandelbrotArea.FaberPullStretch
import Ray.Koebe.Koebe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-!
# Comparing inverse branches on an inner disk
-/

open Set Filter Function Metric
open scoped Topology Real Classical

namespace MandelbrotArea.Periods.CenterGap
noncomputable section

open MandelbrotArea.Univalent Renorm
variable {c x y z a b u v w μ : ℂ} {D L M R r t s ε δ : ℝ} {n k m p q i j : ℕ}
  {B X : Set ℂ} {f g F G : ℂ → ℂ}


/-- A single analytic inverse on a whole disk fixing its center. -/
public structure Back (f g : ℂ → ℂ) (a : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  ana : AnalyticOnNhd ℂ g (ball a R)
  fix : g a = a
  right : ∀ z ∈ ball a R, f (g z) = z

namespace Back
variable (h : Back f g a R)
include h

public lemma inj : InjOn g (ball a R) := by
  intro u hu v hv eq
  calc
    u = f (g u) := (h.right _ hu).symm
    _ = v := by rw [eq,h.right _ hv]

public lemma slope (d : HasDerivAt f μ a) : deriv g a = μ⁻¹ := by
  have df : HasDerivAt f μ (g a) := by rw [h.fix]; exact d
  have dg := (h.ana a (mem_ball_self h.pos)).differentiableAt.hasDerivAt
  apply eq_inv_of_mul_eq_one_right
  apply (df.comp a dg).unique
  apply (hasDerivAt_id' a).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds a h.pos] with z hz using h.right z hz

public lemma grow (d : HasDerivAt f μ a) (l : dist z a < R / 2) :
    dist (g z) a ≤ 4 * ‖μ‖⁻¹ * dist z a := by
  have b := Faber.Pull.forward_growth h.ana h.inj l
  rwa [h.fix,h.slope d,norm_inv] at b

public lemma covers (d : HasDerivAt f μ a) :
    ball a (R * ‖μ‖⁻¹ / 4) ⊆ g '' ball a R := by
  have b := koebe_quarter' h.ana h.inj
  rwa [h.fix,h.slope d,norm_inv] at b

public lemma unique (d : HasDerivAt f μ a) (nz : μ ≠ 0)
    (other : Back f G a r) (l : r ≤ R) : EqOn g G (ball a r) := by
  have sub := ball_subset_ball (x := a) l
  refine (h.ana.mono sub).eqOn_of_preconnected_of_eventuallyEq other.ana
    (convex_ball a r).isPreconnected (mem_ball_self other.pos) ?_
  have ct := (other.ana a (mem_ball_self other.pos)).continuousAt
  have small : ball a (R * ‖μ‖⁻¹ / 4) ∈ 𝓝 (G a) := by
    rw [other.fix]
    have := h.pos
    exact ball_mem_nhds a (by positivity)
  filter_upwards [ball_mem_nhds a other.pos,ct.preimage_mem_nhds small] with z hz hz'
  obtain ⟨y,hy,e⟩ := h.covers d hz'
  have yz : y = z := by rw [← h.right y hy,e,other.right z hz]
  exact yz ▸ e

public lemma step (d : HasDerivAt f μ a) (lo : 1 ≤ ‖μ‖)
    (prev : Back (f^[m]) G a R) : Back (f^[m+1]) (G ∘ g) a (R/8) := by
  have rp := h.pos
  have sub : ball a (R/8) ⊆ ball a R := ball_subset_ball (by linarith)
  have maps : MapsTo g (ball a (R/8)) (ball a R) := by
    intro z hz
    rw [mem_ball] at hz ⊢
    apply (h.grow d (by linarith only [hz,rp])).trans_lt
    have v := mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ lo) (dist_nonneg (x:=z) (y:=a))
    linarith
  refine ⟨by positivity,prev.ana.comp (h.ana.mono sub) maps,?_,?_⟩
  · rw [comp_apply,h.fix,prev.fix]
  intro z hz
  rw [iterate_succ_apply',comp_apply,prev.right _ (maps hz),h.right _ (sub hz)]

public lemma fixed (d : HasDerivAt f μ a) (hi : ‖μ‖ ≤ 2) (nz : μ ≠ 0)
    (e : f z = z) (l : dist z a < R/8) : g z = z := by
  have low : 1 / 2 ≤ ‖μ‖⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (norm_pos_iff.mpr nz) hi
  obtain ⟨y,hy,ey⟩ := h.covers d (mem_ball.mpr (show dist z a < R * ‖μ‖⁻¹ / 4 by
    linarith only [l,mul_le_mul_of_nonneg_left low h.pos.le]))
  have zy := h.right _ hy
  rw [ey,e] at zy
  rwa [← zy] at ey
end Back

/-- The comparison works independently of how the individual analytic branches
were chosen. In particular their values can be compared for arbitrarily many steps. -/
public lemma successor (J : ℕ → ℂ → ℂ) (h : ∀ m, Back (f^[m]) (J m) a R)
    (e : f a = a) (d : HasDerivAt f μ a) (lo : 1 ≤ ‖μ‖) (m : ℕ) :
    EqOn (J (m+1)) (J m ∘ J 1) (ball a (R/8)) := by
  have nz : μ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have one : Back f (J 1) a R := by simpa only [iterate_one] using h 1
  exact (h (m+1)).unique (d.iterate a e (m+1)) (pow_ne_zero _ nz)
    (one.step d lo (h m)) (by linarith only [(h 0).pos])

/-- A distinct fixed point cannot lie too close to a repelling fixed point
with small multiplier if every inverse iterate extends over the disk. -/
public theorem separated (J : ℕ → ℂ → ℂ) (h : ∀ m, Back (f^[m]) (J m) a R)
    (e : f a = a) (d : HasDerivAt f μ a) (lo : 1 < ‖μ‖) (hi : ‖μ‖ ≤ 2)
    (ez : f z = z) (ne : z ≠ a) : R/8 ≤ dist z a := by
  by_contra! l
  have rp := (h 0).pos
  have nz : μ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans lo)
  have one : Back f (J 1) a R := by simpa only [iterate_one] using h 1
  have fz := one.fixed d hi nz ez l
  have fix (m : ℕ) : J m z = z := by
    induction m with
    | zero => exact (h 0).right z (mem_ball.mpr (by linarith))
    | succ i ih =>
      rw [successor J h e d lo.le i (mem_ball.mpr l),comp_apply,fz,ih]
  obtain ⟨m,small⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1/4 by norm_num)
    (inv_lt_one_of_one_lt₀ lo)
  have g := (h m).grow (d.iterate a e m) (show dist z a < R/2 by linarith)
  rw [fix m,norm_pow,← inv_pow] at g
  have gt := mul_lt_mul_of_pos_right (show 4 * ‖μ‖⁻¹ ^ m < 1 by linarith) (dist_pos.mpr ne)
  exact (not_lt_of_ge g) (by simpa only [one_mul] using gt)

/-- The quadratic family supplies a compatible system on any disk
missing the whole critical orbit, without an assumption on its shape. -/
public theorem system (rp : 0 < R) (away : Expansion.misses c a R)
    (e : (quad c)^[p] a = a) :
    ∃ J : ℕ → ℂ → ℂ, ∀ m, Back (((quad c)^[p])^[m]) (J m) a R := by
  refine Classical.axiomOfChoice (β := fun _ : ℕ ↦ ℂ → ℂ)
    (r := fun m g ↦ Back (((quad c)^[p])^[m]) g a R) ?_
  intro m
  rw [← iterate_mul]
  obtain ⟨g,h,fix⟩ := Expansion.pullback rp away
    (show (quad c)^[p*m] a = a by rw [iterate_mul]; exact iterate_fixed e m)
  let u := fun z : ℂ ↦ (z-a) / (R : ℂ)
  have inside : MapsTo u (ball a R) disk := by
    intro z hz
    rw [mem_ball] at hz
    apply mem_ball_zero_iff.mpr
    unfold u
    rwa [norm_div,Complex.norm_real,Real.norm_of_nonneg rp.le,div_lt_one rp,← dist_eq_norm]
  have ua : AnalyticOnNhd ℂ u (ball a R) := fun _ _ ↦
    (analyticAt_id.sub analyticAt_const).div_const
  refine ⟨g ∘ u,rp,h.ana.comp ua inside,?_,?_⟩
  · simp [u,fix]
  intro z hz
  rw [comp_apply,h.solves _ (inside hz)]
  unfold u
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr rp.ne'),add_sub_cancel]

/-- Point separation at the distance scale of the critical orbit. -/
public theorem quadratic_separation (rp : 0 < R) (away : Expansion.misses c a R)
    (e : (quad c)^[p] a = a) (lo : 1 < ‖mulAt c a p‖) (hi : ‖mulAt c a p‖ ≤ 2)
    (ez : (quad c)^[p] z = z) (ne : z ≠ a) : R/8 ≤ dist z a := by
  obtain ⟨J,h⟩ := system rp away e
  exact separated J h e (state c a p).2 lo hi ez ne

end
end MandelbrotArea.Periods.CenterGap
