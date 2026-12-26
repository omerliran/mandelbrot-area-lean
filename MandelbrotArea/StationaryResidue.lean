module

public import MandelbrotArea.StationaryRatios
import MandelbrotArea.StationaryChart
import MandelbrotArea.PreSchwarzian
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Transport of cyclic residues in derivative-scaled charts

The second derivative of a partial forward iterate records the change
of the simple-pole coefficient. The return inverse gives a univalence
disk for every such partial iterate and hence an absolute bound on
the change after rescaling.
-/

open Function Set Metric

namespace MandelbrotArea.Periods.Stationary
noncomputable section

variable {c z a : ℂ} {p i j l : ℕ} {r : ℕ → ℝ} {b : ℕ → ℂ}

private lemma residue_step (hp : 0 < p) (close : b p = b 0)
    (step : ∀ i < p, b i = 2*point c z i*b (i+1) + 1/point c z i) (k : ℕ) :
    b (k%p) = 2*point c z (k%p)*b ((k+1)%p) + 1/point c z (k%p) := by
  have m := Nat.mod_lt k hp
  have next : b (k%p+1) = b ((k+1)%p) := by
    rw [← Nat.mod_add_mod k p 1]
    rcases (show k%p+1 ≤ p from m).eq_or_lt with t | t
    · rw [t,Nat.mod_self,close]
    · rw [Nat.mod_eq_of_lt t]
  exact (step _ m).trans (by rw [next])

private lemma second_step (c a : ℂ) (l : ℕ) :
    deriv (deriv ((quad c)^[l+1])) a = 2 * mulAt c a l ^ 2 +
      2 * point c a l * deriv (deriv ((quad c)^[l])) a := by
  have an : AnalyticAt ℂ (quad c) ((quad c)^[l] a) :=
    (analyticAt_id.pow 2).add analyticAt_const
  have d : deriv (quad c) = fun x ↦ 2*x := funext fun x ↦ (quad_deriv c x).deriv
  have dd : deriv (fun x : ℂ ↦ 2*x) = fun _ ↦ 2 := funext fun x ↦ by simp
  rw [iterate_succ',Univalent.second_comp an (Renorm.iterate_entire c l a (mem_univ _)),
    (state _ _ _).2.deriv,d,dd]
  rfl

/-- Exact second-derivative formula across any number of turns of the cycle. -/
public theorem residue_second (e : ExactMark c z p) (ne : mulAt c z p ≠ 0)
    (close : b p = b 0)
    (step : ∀ i < p, b i = 2*point c z i*b (i+1) + 1/point c z i)
    (hi : i < p) (l : ℕ) :
    deriv (deriv ((quad c)^[l])) (point c z i) =
      mulAt c (point c z i) l * (b i - b ((i+l)%p) * mulAt c (point c z i) l) := by
  have hp := Nat.zero_lt_of_lt hi
  induction l with
  | zero => simp [Nat.mod_eq_of_lt hi,mulAt,orbit]
  | succ l ih =>
    have hit : point c (point c z i) l = point c z ((i+l)%p) := by
      have per : IsPeriodicPt (quad c) p z := e.1
      unfold point
      rw [← iterate_add_apply,Nat.add_comm l i,per.iterate_mod_apply]
    have nz := point_nonzero ne _ (Nat.mod_lt (i+l) hp)
    rw [second_step,ih,mulAt_step,hit,residue_step hp close step (i+l),
      show i+l.succ = i+l+1 by omega]
    field_simp
    ring

/-- The same univalence disk works for all prefixes of a full return. -/
public lemma frame_injective (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (up : ‖mulAt c z p‖ ≤ 2) (fr : Frame c z p r) (hi : i < p) (hl : l ≤ p) :
    InjOn ((quad c)^[l]) (ball (point c z i) (r i/8)) := by
  obtain ⟨rp,_,g,back⟩ := fr i hi
  have d : HasDerivAt ((quad c)^[p]) (mulAt c z p) (point c z i) := by
    rw [← turn e (Nat.zero_lt_of_lt hi) i]
    exact (state _ _ _).2
  have low : (1:ℝ)/2 ≤ ‖mulAt c z p‖⁻¹ := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (one_pos.trans_le lo) up
  have cover : ball (point c z i) (r i/8) ⊆ g '' ball (point c z i) (r i) :=
    (ball_subset_ball (by
      linarith only [mul_le_mul_of_nonneg_left low rp.le])).trans (back.covers d)
  intro x hx y hy same
  obtain ⟨u,hu,rfl⟩ := cover hx
  obtain ⟨v,hv,rfl⟩ := cover hy
  have eq := congrArg ((quad c)^[p-l]) same
  rw [← iterate_add_apply,← iterate_add_apply,Nat.sub_add_cancel hl,
    back.right _ hu,back.right _ hv] at eq
  exact congrArg g eq

private lemma ratio_on_ball {R : ℝ} {f : ℂ → ℂ} (rp : 0 < R)
    (an : AnalyticOnNhd ℂ f (ball a R)) (inj : InjOn f (ball a R)) :
    R * ‖deriv (deriv f) a / deriv f a‖ ≤ 4 := by
  have maps : MapsTo (chart a R) (ball 0 1) (ball a R) := by
    intro w hw
    rw [mem_ball,chart_center _ _ rp]
    exact mul_lt_of_lt_one_right rp (mem_ball_zero_iff.mp hw)
  have ana : AnalyticOnNhd ℂ (f ∘ chart a R) (ball 0 1) :=
    fun w hw ↦ (an _ (maps hw)).comp (chart_analytic _ _ _)
  have bb := Univalent.bieberbach_ratio ana (inj.comp (chart_injective _ rp).injOn maps)
  have src := chart_analytic a R 0
  have dst := an _ (maps (mem_ball_self one_pos))
  have d : deriv (chart a R) = fun _ ↦ (R : ℂ) := funext fun x ↦ (chart_deriv a R x).deriv
  rw [Univalent.second_comp dst src,deriv_comp _ dst.differentiableAt src.differentiableAt,
    chart_zero,d,deriv_const',mul_zero,add_zero] at bb
  have nz := inj.deriv_ne_zero isOpen_ball (mem_ball_self rp) (an _ (mem_ball_self rp))
  have rn := Complex.ofReal_ne_zero.mpr rp.ne'
  have eq : deriv (deriv f) a * (R:ℂ)^2 / (deriv f a * R) =
      (R:ℂ) * (deriv (deriv f) a / deriv f a) := by field_simp
  rwa [eq,norm_mul,Complex.norm_real,Real.norm_of_nonneg rp.le] at bb

/-- Transport from any mark to another costs at most 32 in chart units. -/
public theorem residue_add (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (up : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (close : b p = b 0)
    (step : ∀ i < p, b i = 2*point c z i*b (i+1) + 1/point c z i)
    (hi : i < p) (hj : j < p) :
    r j * ‖b j‖ ≤ r i * ‖b i‖ + 32 := by
  have length : ∃ l ≤ p, (i+l)%p = j := by
    by_cases h : i ≤ j
    · exact ⟨j-i,by omega,by rw [Nat.add_sub_of_le h,Nat.mod_eq_of_lt hj]⟩
    · refine ⟨p+j-i,by omega,?_⟩
      rw [Nat.add_sub_of_le (by omega : i ≤ p+j),Nat.add_mod_left,Nat.mod_eq_of_lt hj]
  obtain ⟨l,hl,hit⟩ := length
  have ne := norm_pos_iff.mp (one_pos.trans_le lo)
  have rp := (fr i hi).1
  have hp := Nat.zero_lt_of_lt hi
  have nz : mulAt c (point c z i) l ≠ 0 :=
    earlier_nonzero ((turn e hp i).trans_ne ne) l hl
  have scale := (ratios e hp lo s fr hi (show l ≤ 2*p by omega)).1
  rw [hit] at scale
  have inj := frame_injective e lo up fr hi hl
  have bb := ratio_on_ball (by positivity : 0 < r i/8)
    ((Renorm.iterate_entire c l).mono (subset_univ _)) inj
  have der : deriv ((quad c)^[l]) (point c z i) = mulAt c (point c z i) l :=
    (state _ _ _).2.deriv
  rw [residue_second e ne close step hi l,der,hit,mul_div_cancel_left₀ _ nz] at bb
  have gap := norm_sub_norm_le (b j * mulAt c (point c z i) l) (b i)
  rw [norm_sub_rev,norm_mul] at gap
  apply (mul_le_mul_of_nonneg_right scale (norm_nonneg (b j))).trans
  linarith only [bb,mul_le_mul_of_nonneg_left gap rp.le]

/-- A uniform bound for the simple coefficients at all the marks. -/
public theorem residue_bound (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (up : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (close : b p = b 0)
    (step : ∀ i < p, b i = 2*point c z i*b (i+1) + 1/point c z i)
    (hi : i < p) (hj : j < p) :
    r j * ‖b j‖ ≤ 32 * (1 + r i * ‖b i‖) := by
  refine (residue_add e lo up s fr close step hi hj).trans ?_
  linarith only [mul_nonneg (fr i hi).1.le (norm_nonneg (b i))]

/-- In coordinates at a smallest mark, divide all the residues by one
common normalization to bound every simple coefficient by 33. -/
public theorem residue_scaled (e : ExactMark c z p) (lo : 1 ≤ ‖mulAt c z p‖)
    (up : ‖mulAt c z p‖ ≤ 2) (s : ∀ i < p, r i = r 0 * ‖mulAt c z i‖)
    (fr : Frame c z p r) (close : b p = b 0)
    (step : ∀ i < p, b i = 2*point c z i*b (i+1) + 1/point c z i)
    (hi : i < p) (hj : j < p) (small : r i ≤ r j) :
    ‖(r i : ℂ) * b j‖ ≤ 33 * max 1 ‖(r i : ℂ) * b i‖ := by
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (fr i hi).1.le]
  refine (mul_le_mul_of_nonneg_right small (norm_nonneg (b j))).trans
    ((residue_add e lo up s fr close step hi hj).trans ?_)
  linarith only [le_max_left (1:ℝ) (r i * ‖b i‖),le_max_right (1:ℝ) (r i * ‖b i‖)]

end
end MandelbrotArea.Periods.Stationary
