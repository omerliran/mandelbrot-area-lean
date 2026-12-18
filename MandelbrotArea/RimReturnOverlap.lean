module

public import MandelbrotArea.RimReturnCrosses
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Strict decrease of the conformal scales at intersecting inverse disks
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}


open Renorm.Contraction Renorm.Contraction.Carve Recurrence MandelbrotArea.Univalent
open Univalent.Cut
open MandelbrotArea.Rigidity
namespace Landing
variable {m l k : ℕ} {T M₀ τ : ℝ}
namespace FullPull
variable {S : Set ℂ}

open Univalent.Punctured
variable {d e b₀ h H₀ η κ α β : ℝ} {G F φ ψ : ℂ → ℂ}

namespace Overlap

public lemma shifted (h : Chart c R j F G) (l : i ≤ j) :
    Chart c R (j-i) F ((quad c)^[i] ∘ G) := by
  have e (z) (m : z ∈ disk) :
      (quad c)^[j-i] (((quad c)^[i] ∘ G) z) = F z := by
    rw [comp_apply,← iterate_add_apply,Nat.sub_add_cancel l,h.solves _ m]
  refine ⟨h.target,h.base,h.bound,⟨?_,?_⟩,e⟩
  · exact fun _ t ↦ ((Envelope.entire c i).analyticAt _).comp (h.source.ana _ t)
  intro x a y b d
  apply h.target.inj a b
  rw [← e _ a,← e _ b,d]

public lemma compact (h : Sheet f) (u : r < 1) (p : ‖v‖ ≤ r) :
    (1-r)*‖deriv f 0‖ ≤ 8*‖deriv f v‖ ∧
      ‖deriv f v‖*(1-r)^3 ≤ 2*‖deriv f 0‖ := by
  have t := p.trans_lt u
  constructor
  · exact (mul_le_mul_of_nonneg_right (sub_le_sub_left p _) (norm_nonneg _)).trans
      (Univalent.reverse_growth h.ana h.inj t).2
  have m := (le_div_iff₀ (pow_pos (sub_pos.mpr t) 3)).mp
    (Univalent.derivative_upper h.ana h.inj t)
  exact ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr u.le)
    (sub_le_sub_left p _) 3) (norm_nonneg (deriv f v))).trans m).trans
      ((mul_le_mul_of_nonneg_left (by linarith only [t] : 1 + ‖v‖ ≤ 2)
        (norm_nonneg _)).trans_eq (mul_comm _ _))

public lemma center (h : Chart c R j F G) (b : Chart c R i f g)
    (l : i < j) (u : r < 1) (p : ‖v‖ ≤ r) (q : ‖w‖ ≤ r) (e : g v = G w) :
    ‖(quad c)^[i] (G 0)‖ ≤ stretch r * (1024*R) := by
  have H := shifted h l.le
  have a : (0:ℂ) ∉ ((quad c)^[i] ∘ G) '' disk := by
    rintro ⟨z,t,y⟩
    have k := H.slope t
    have t₀ := norm_pos_iff.mpr (H.target.inj.deriv_ne_zero isOpen_ball t
      (H.target.ana _ t))
    rw [← k] at t₀
    exact point_nonzero (norm_pos_iff.mp (pos_of_mul_pos_left t₀ (norm_nonneg _))) 0
      (by omega) y
  have s := H.source.opposite a (q.trans_lt u)
  rw [comp_apply,comp_apply,← e,b.solves v (mem_ball_zero_iff.mpr (p.trans_lt u)),
    dist_zero_right,dist_zero_right] at s
  exact s.trans (mul_le_mul (stretch_mono (norm_nonneg _) q u)
    (mem_ball_zero_iff.mp (b.bound (mem_ball_zero_iff.mpr (p.trans_lt u)))).le
    (norm_nonneg _) (sq_nonneg _))

end Overlap

public lemma Overlap.relative (h : Chart c R j F G) (b : Chart c R i f g)
    (l : i < j) (u : r < 1) (p : ‖v‖ ≤ r) (q : ‖w‖ ≤ r) (e : g v = G w) :
    (1-r)^8 * ‖deriv f 0‖ * ‖deriv G 0‖ ≤
      256 * ‖deriv g 0‖ * ‖deriv ((quad c)^[i] ∘ G) 0‖ := by
  let J := (quad c)^[i] ∘ G
  have s : ‖deriv f v‖ * ‖deriv G w‖ = ‖deriv g v‖ * ‖deriv J w‖ := by
    have d := (state c (G w) i).2.comp w
      (h.source.ana _ (mem_ball_zero_iff.mpr (q.trans_lt u))).differentiableAt.hasDerivAt
    have t : deriv J w = mulAt c (G w) i * deriv G w := d.deriv
    rw [t,norm_mul,← b.slope (mem_ball_zero_iff.mpr (p.trans_lt u)),e]
    ring
  have o := sub_pos.mpr u
  have H := mul_le_mul (compact b.target u p).1
    (compact h.source u q).1 (by positivity) (by positivity)
  have K := mul_le_mul (compact b.source u p).2
    (compact (shifted h l.le).source u q).2 (by positivity) (by positivity)
  calc
    _ = (1-r)^6 * ((1-r)*‖deriv f 0‖ * ((1-r)*‖deriv G 0‖)) := by ring
    _ ≤ (1-r)^6 * (8*‖deriv f v‖ * (8*‖deriv G w‖)) :=
      mul_le_mul_of_nonneg_left H (by positivity)
    _ = 64 * ((1-r)^6 * (‖deriv f v‖ * ‖deriv G w‖)) := by ring
    _ = 64 * (‖deriv g v‖*(1-r)^3 * (‖deriv J w‖*(1-r)^3)) := by rw [s]; ring
    _ ≤ 64 * (2*‖deriv g 0‖ * (2*‖deriv J 0‖)) :=
      mul_le_mul_of_nonneg_left K (by norm_num)
    _ = _ := by unfold J; ring

/-- If two compact parts of inverse sheets meet, then the later
sheet has arbitrarily smaller conformal radius. The gap in time only
needs to be positive. -/
public theorem Missing.overlap (a : Missing c) (u : r < 1) (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {R i j f g F G v w}, 0 < R → R < δ → i < j →
      Chart c R i f g → R ≤ ‖deriv f 0‖ → Chart c R j F G →
      (∀ k < j, R ≤ ‖(quad c)^[k] (G 0)‖) →
      ‖v‖ ≤ r → ‖w‖ ≤ r → g v = G w → ‖deriv G 0‖ < ε * ‖deriv g 0‖ := by
  let T := 1 + stretch r * 1024
  let M := 1024*256/((1-r)^8*ε)
  have v₁ := sub_pos.mpr u
  have z : 0 ≤ stretch r := sq_nonneg _
  have t : 1 ≤ T := le_add_of_nonneg_right (by positivity)
  have t₀ := one_pos.trans_le t
  have N : ¬ Repeats c M T := fun y ↦ a ⟨_,_,by unfold M; positivity,t,y⟩
  unfold Repeats at N
  push Not at N
  obtain ⟨δ,d,h⟩ := N
  refine ⟨δ/T,by positivity,?_⟩
  intro R i j f g F G v w o b l f₀ d₀ g₀ y P Q E
  let J := (quad c)^[i] ∘ G
  have H := Overlap.shifted g₀ l.le
  have V : ‖J 0‖ ≤ T * R := by
    rw [show J 0 = (quad c)^[i] (G 0) from rfl]
    unfold T
    linarith only [o,Overlap.center g₀ f₀ l u P Q E]
  have X : M < ‖mulAt c (J 0) (j-i)‖ := by
    refine lt_of_not_ge fun s ↦ h _ (Nat.sub_pos_of_lt l) _ (V.trans_lt
      (by rw [mul_comm];exact (lt_div_iff₀ t₀).mp b))
      ⟨(H.solves 0 origin).trans H.base,?_,s⟩
    intro k m
    apply V.trans
    apply mul_le_mul_of_nonneg_left _ t₀.le
    rw [show J 0 = (quad c)^[i] (G 0) from rfl,← iterate_add_apply]
    exact y _ (by omega)
  have B : 0 < ‖deriv J 0‖ := norm_pos_iff.mpr
    (H.source.inj.deriv_ne_zero isOpen_ball origin (H.source.ana _ origin))
  have A := (mul_lt_mul_of_pos_right X B).trans_le
    ((H.slope origin).le.trans (origin_bound H.target H.bound H.base))
  unfold M at A
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at A
  have G₀ : 0 < ‖deriv g 0‖ := norm_pos_iff.mpr
    (f₀.source.inj.deriv_ne_zero isOpen_ball origin (f₀.source.ana _ origin))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1024*(1-r)^8*R by positivity)
  have W := Overlap.relative g₀ f₀ l u P Q E
  change _ ≤ 256*‖deriv g 0‖ * ‖deriv J 0‖ at W
  linarith only [mul_lt_mul_of_pos_left A G₀,mul_le_mul_of_nonneg_left W
    (by norm_num : (0:ℝ) ≤ 1024),mul_le_mul_of_nonneg_left d₀
    (show 0 ≤ 1024*(1-r)^8*‖deriv G 0‖ by positivity)]

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
