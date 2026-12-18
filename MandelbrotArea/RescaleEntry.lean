module

public import MandelbrotArea.RescaleMiddle
public import MandelbrotArea.RimReturnGapReturn
public import MandelbrotArea.InverseLoss
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Schwarz
import Ray.Analytic.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Ray.Koebe.Koebe

/-!
# The width of an entire pullback at a first return
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

open Ramified.Landing.FullPull.Gap (entry_inverse price_pos first_return)

@[expose] public def bufferFactor : ℝ := 512*Ramified.Landing.FullPull.Gap.price+2

public lemma buffer_large : 2 < bufferFactor := by
  unfold bufferFactor
  linarith only [price_pos]

public lemma room (p : 0 < r) (e : ‖y‖ < r) :
    128*r < (bufferFactor*r-‖y‖)/(4*Ramified.Landing.FullPull.Gap.price) := by
  rw [lt_div_iff₀ (mul_pos (by norm_num) price_pos)]
  unfold bufferFactor
  linarith only [e,p]

/-- The bound on the entering derivative controls the width of the
whole inverse sheet. -/
public lemma inverse_width (s : NoShort c (m+1)) (p : 0 < R) (a : ‖x‖ ≤ R)
    (e : (quad c)^[m+1] x = y) (b : ‖y‖ < R)
    (u : ∀ j < m, R ≤ ‖(quad c)^[j+1] x‖)
    (g' : Pullback c y m ((R-‖y‖)/(4*Ramified.Landing.FullPull.Gap.price)) g)
    (w : g 0 = quad c x) :
    ‖deriv g 0‖ ≤ 9*R^2 := by
  have t := (first_return s p a e b u).1
  have z := g'.slope Charts.center_mem
  rw [w] at z
  have q := pos_of_mul_pos_left (z.trans_gt g'.pos) (norm_nonneg _)
  rw [eq_div_iff (mul_pos (by norm_num) price_pos).ne'] at z
  apply le_of_mul_le_mul_right _ q
  apply le_of_mul_le_mul_right _ price_pos
  linarith only [z,t]

public lemma piece_limit (h : Pullback c y m R g) (w : 128*r ≤ R) (e : ‖y‖ < r)
    (k : IsPreconnected U) (u : g 0 ∈ U) (b : MapsTo ((quad c)^[m]) U (ball 0 r))
    (a : z ∈ U) : 32*dist z (g 0) ≤ ‖deriv g 0‖ := by
  have l (z) (t : z ∈ U) : 64*dist ((quad c)^[m] z) y ≤ R := by
    rw [dist_eq_norm]
    linarith only [w,e,mem_ball_zero_iff.mp (b t),norm_sub_le ((quad c)^[m] z) y]
  have v := stays h k (fun z t ↦ by linarith only [l z t,h.pos]) u
  obtain ⟨y',m',rfl⟩ := v a
  have f := l _ a
  rw [h.solves _ m',dist_eq_norm,add_sub_cancel_left,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg h.pos.le] at f
  apply Contraction.short_growth h.ana h.inj
  apply le_of_mul_le_mul_left _ h.pos
  linarith only [f]

/-- Pull back any connected set at a last small visit.
The subsequent orbit, up to but excluding the endpoint, stays
outside the enlarged disk. -/
public theorem entry_piece (s : c ∉ attracting) (p : 0 < r) (k : IsPreconnected U)
    (o : x ∈ U) (a : ‖x‖ ≤ bufferFactor*r)
    (u : ∀ j < m, bufferFactor*r ≤ ‖(quad c)^[j+1] x‖)
    (b : MapsTo ((quad c)^[m+1]) U (ball 0 r)) :
    U ⊆ ball 0 (2*bufferFactor*r) := by
  let R := bufferFactor*r
  let y := (quad c)^[m+1] x
  have v := mem_ball_zero_iff.mp (b o)
  have t : r < R := lt_mul_of_one_lt_left p (by linarith only [buffer_large])
  have q := p.trans t
  have h : ‖y‖ < R := v.trans t
  have e : NoShort c (m+1) := fun _ _ w ↦ s (mem_iUnion.mpr ⟨_,w⟩)
  have l : Backward.Clear c (quad c x) m R := u
  obtain ⟨g,j,d⟩ := entry_inverse l q h (e.weaken (Nat.le_succ _))
  have z := inverse_width e q a (show (quad c)^[m+1] x = y from rfl) h u j d
  have f : MapsTo ((quad c)^[m]) (quad c '' U) (ball 0 r) := by
    rintro _ ⟨w,k,rfl⟩
    exact b k
  have a' := k.image (quad c) ((iterate_entire c 1).continuousOn.mono (subset_univ _))
  have g' : g 0 ∈ quad c '' U := d.symm ▸ mem_image_of_mem _ o
  intro w y'
  have A := piece_limit j (room p v).le v a' g' f (mem_image_of_mem _ y')
  rw [d] at A
  have D := dist_triangle (quad c w) (quad c x) c
  have B (w) : dist (quad c w) c = ‖w‖^2 := by
    rw [quad,dist_eq_norm,add_sub_cancel_right,norm_pow]
  rw [B w,B x] at D
  rw [mem_ball_zero_iff,mul_assoc]
  apply lt_of_pow_lt_pow_left₀ 2 (by change 0 ≤ 2*R; positivity)
  change ‖w‖^2 < (2*R)^2
  linarith only [z,A,D,pow_le_pow_left₀ (norm_nonneg x) a 2,sq_pos_of_pos q]

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
