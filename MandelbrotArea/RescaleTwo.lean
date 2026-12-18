module

public import MandelbrotArea.RescaleShortReturn
public import MandelbrotArea.RescaleSelect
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
# Two strictly ordered univalent returns from one close pair
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits.Rescaling
noncomputable section

open Expansion Julia Envelope Recurrence Susceptibility Punctures Preimages

variable {a c x y z w v u t : ℂ} {R B ε δ r s d b K A T : ℝ} {i j k l n q p m : ℕ}
  {f g : ℂ → ℂ} {L : ℕ → ℂ → ℂ} {U : Set ℂ}

/-- A last transition followed by the exact landing at zero.
The terminal piece has positive length and is strictly shorter
than the preceding one. -/
public structure Two (c w : ℂ) (n : ℕ) (B : ℝ) (i j l : ℕ) : Prop where
  root : (quad c)^[n] w = 0
  big : 100000 ≤ B
  index : j+1+l = n
  pos : 0 < l
  step : Timed c w n (2*B^2) i j
  short : l < gap i j
  tail : Branch c n l B (2*B*sqsize c w j)
  small : B*‖(quad c)^[j] w‖ ≤ 10000

public lemma Timed.weaken {D : ℝ} (h : Timed c w n D i j) (k : 144 ≤ B) (u : B ≤ D) :
    Timed c w n B i j := by
  have p : 0 < sqsize c w i := h.scale.positive
  have r := h.increase (k.trans u)
  have a : 0 ≤ sqsize c w j := (p.trans r).le
  have v := mul_le_mul_of_nonneg_right u p.le
  have y := h.scale
  have w' : Branch c n (gap i j) B (sqsize c w i) := by
    refine ⟨p,by linarith only [k],y.short,y.univalent.mono (ball_subset_ball v),?_⟩
    obtain ⟨z,q,t⟩ := y.zero
    exact ⟨z,q,(mul_le_mul_of_nonneg_right u dist_nonneg).trans_lt t⟩
  have t : Jump c w n B i j := by
    refine ⟨h.lt,h.stop,w',v.trans_lt h.growth,
      (mul_le_mul_of_nonneg_right u (norm_nonneg _)).trans h.ret,?_⟩
    exact fun m g z f e ↦ h.omits m g z (f.trans (mul_le_mul_of_nonneg_right u dist_nonneg))
      (e.trans v)
  refine ⟨⟨t,?_,?_⟩,h.prior,h.residual⟩
  · exact fun q x y z f ↦ v.trans_lt (h.late q x y z f)
  exact fun q x z f ↦ (mul_le_mul_of_nonneg_right u a).trans_lt (h.last q x z f)

public lemma terminal_zero (y : (quad c)^[n] w = 0) (u : j+1+l = n) :
    (quad c)^[l] ((quad c)^[j+1] w) = 0 ∧
    dist ((quad c)^[j+1] w) c = sqsize c w j := by
  constructor
  · rw [← iterate_add_apply,Nat.add_comm,u,y]
  rw [iterate_succ_apply',quad,dist_eq_norm,add_sub_cancel_right,norm_pow,sqsize]

public lemma terminal_positive (s : c ∈ exceptional) (z : (quad c)^[n] w = 0)
    (u : j+1+l = n) (b : 100000 ≤ B) (d : B*‖(quad c)^[j] w‖ ≤ 10000) : 0 < l := by
  by_contra! v
  have t : ‖(quad c)^[j] w‖ ≤ 1/10 := by
    linarith only [d,mul_le_mul_of_nonneg_right b (norm_nonneg ((quad c)^[j] w))]
  obtain ⟨h,r⟩ := terminal_zero z u
  rw [show l = 0 by omega,iterate_zero_apply] at h
  rw [h,dist_zero_left,sqsize] at r
  linarith only [r,outside_small s.2,pow_le_pow_left₀ (norm_nonneg _) t 2]

public lemma Timed.shorter (h : Timed c w n B i j) (b : 144 ≤ B)
    (z : (quad c)^[n] w = 0) (u : j+1+l = n)
    (m : InjOn ((quad c)^[l]) (ball c (B*sqsize c w j))) : l < gap i j := by
  have a := h.residual
  by_contra! v
  have e : gap i j = l := by omega
  obtain ⟨x,f,g⟩ := h.scale.zero
  rw [e] at f
  obtain ⟨d,r⟩ := terminal_zero z u
  have t := h.increase b
  have p := h.scale.positive.trans t
  have y : dist x c < sqsize c w j := by
    linarith only [g,t,mul_le_mul_of_nonneg_right b (dist_nonneg (x:=x) (y:=c)),dist_nonneg (x:=x) (y:=c)]
  have o : sqsize c w j < B*sqsize c w j := by
    linarith only [mul_le_mul_of_nonneg_right b p.le,p]
  have i := m (mem_ball.mpr (y.trans o)) (mem_ball.mpr (r.trans_lt o)) (f.trans d.symm)
  exact y.ne (i ▸ r : dist x c = sqsize c w j)

public theorem Window.two (h : Window c n w v L R ε) (s : c ∈ exceptional)
    (z : (quad c)^[n] w = 0) (b : 100000 ≤ B) (a : 192*ε ≤ 1)
    (k : 10^9*Real.log B < R) (m : 6*Real.log (2*B^2)+36*π < R)
    (o : ∀ x ∈ zeros c n, dist w c ≤ K*dist x c)
    (f : 2*K+1 ≤ (2*B^2)^2) : ∃ i j l, Two c w n B i j l := by
  have b' : 144 ≤ 2*B^2 := by nlinarith only [b]
  obtain ⟨i,j,p,h'⟩ := h.finish_at (fun _ _ g ↦ s.2 (mem_iUnion.mpr ⟨_,g⟩)) b' a m o f
  obtain ⟨l,u⟩ := Nat.exists_eq_add_of_le h'.stop
  have d := h.peak_size s z h'.stop p (by linarith only [a,h.error])
    (by linarith only [b] : 1 ≤ B) k
  have g : 1 ≤ 2*B^2 := by linarith only [b']
  have t := Real.log_nonneg g
  have v : 4*π < R := by linarith only [m,t,Real.pi_pos]
  have w' : 2*(Real.log (2*B^2) + π) < R := by linarith only [m,t,Real.pi_pos]
  have y : 64*ε ≤ 1 := by linarith only [a,h.error]
  refine ⟨i,j,l,z,b,u.symm,terminal_positive s z u.symm b d,h',?_,?_,d⟩
  · exact h'.shorter b' z u.symm (h.tail_disk h'.stop p y g v w' u.symm.le)
  exact h.tail_branch z h'.stop p y (by linarith only [b]) v w' u.symm

end
end MandelbrotArea.Periods.Renorm.Visits.Rescaling
