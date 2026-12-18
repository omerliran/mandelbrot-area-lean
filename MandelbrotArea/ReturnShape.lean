module

public import MandelbrotArea.ReflectedMean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Bounds for one real return

All intervals are in the squared input u. The spatial assumptions
can be propagated separately from the parameter derivatives.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Doubling
noncomputable section

@[expose] public def segment (j : ℕ) (t : ℝ) := Icc 0 (p j t ^ 2)

@[expose] public def ξ (j : ℕ) (t u : ℝ) := e j t u / m j t u

@[expose] public def ratio (j : ℕ) (t : ℝ) := p (j+1) t / p j t

public structure Shape (j : ℕ) (t : ℝ) : Prop where
  pos : 0 < p j t
  slope : ∀ u ∈ segment j t, 0 < m j t u
  convex : ∀ u ∈ segment j t, 0 ≤ e j t u
  curve : ∀ u ∈ segment j t, p j t^2 * e j t u ≤ 11/25 * m j t u
  mono : MonotoneOn (ξ j t) (segment j t)

public structure Ratio (j : ℕ) (t : ℝ) : Prop where
  nn : 0 ≤ p (j+1) t
  bound : p (j+1) t ≤ 42/100 * p j t

variable {j : ℕ} {t u : ℝ}

public lemma start : 0 ∈ segment j t := left_mem_Icc.mpr (sq_nonneg _)
public lemma finish : p j t^2 ∈ segment j t := right_mem_Icc.mpr (sq_nonneg _)

namespace Shape

variable (d : Shape j t)
include d

public lemma m_anti : AntitoneOn (m j t) (segment j t) :=
  fall fun u hu ↦ ⟨_,m_space j t u,neg_nonpos.mpr (d.convex _ hu)⟩

public lemma G_anti : AntitoneOn (G j t) (segment j t) :=
  fall fun u hu ↦ ⟨_,G_space j t u,neg_nonpos.mpr (d.slope _ hu).le⟩

public lemma ξ_nn (l : u ∈ segment j t) : 0 ≤ ξ j t u :=
  div_nonneg (d.convex _ l) (d.slope _ l).le

public lemma ξ_eq (l : u ∈ segment j t) : ξ j t u*m j t u = e j t u :=
  div_mul_cancel₀ _ (d.slope _ l).ne'

public lemma ξ_bound (l : u ∈ segment j t) : p j t^2*ξ j t u ≤ 11/25 := by
  apply (mul_le_mul_iff_left₀ (d.slope _ l)).mp
  rw [mul_assoc,d.ξ_eq l]
  exact d.curve _ l

public lemma bend (l : u ∈ segment j t) : 0 ≤ m j t u - 2*u*e j t u := by
  linarith [d.curve _ l,mul_le_mul_of_nonneg_right l.2 (d.convex _ l),d.slope _ l]

public lemma radius_mono : MonotoneOn (fun x ↦ x*m j t (x^2)) (Icc 0 (p j t)) := by
  apply rise
  intro x hx
  have b : x^2 ∈ segment j t := ⟨sq_nonneg _,pow_le_pow_left₀ hx.1 hx.2 2⟩
  refine ⟨_,(hasDerivAt_id' x).fun_mul ((m_space j t (x^2)).comp x
    ((hasDerivAt_id' x).fun_pow 2)),?_⟩
  push_cast
  simp only [pow_one]
  linarith [d.bend b]

public lemma tangent (l : u ∈ segment j t) : p j t - m j t 0*u ≤ G j t u := by
  have v : MonotoneOn (fun x ↦ G j t x + m j t 0*x) (segment j t) := by
    apply rise
    intro x hx
    exact ⟨_,(G_space j t x).fun_add ((hasDerivAt_id' x).const_mul (m j t 0)),
      by linarith [d.m_anti start hx hx.1]⟩
  have b : p j t + m j t 0 * 0 ≤ G j t u + m j t 0*u := v start l l.1
  linarith

public theorem endpoints :
    39/50 * (p j t * m j t 0) ≤ 1+ratio j t ∧
    1+ratio j t ≤ p j t * m j t 0 ∧
    39/50 * (1+ratio j t) ≤ p j t * m j t (p j t^2) ∧
    p j t * m j t (p j t^2) ≤ 1+ratio j t := by
  obtain ⟨a,b,c,r⟩ := slope_bounds (sq_pos_of_pos d.pos) (by norm_num : (0:ℝ) ≤ 11/25)
    (G_space j t) (m_space j t) d.m_anti d.curve
  have he : (1+ratio j t)*p j t = G j t 0-G j t (p j t^2) := by
    rw [add_mul,one_mul,ratio,div_mul_cancel₀ _ d.pos.ne',p_next]
    change p j t + -_ = p j t - _
    ring
  refine ⟨?_,?_,?_,?_⟩ <;> apply (mul_le_mul_iff_left₀ d.pos).mp <;> linarith

public lemma ratio_eq : ratio j t * p j t = p (j+1) t :=
  div_mul_cancel₀ _ d.pos.ne'

public lemma fraction (r : Ratio j t) : ratio j t ∈ Icc (0:ℝ) (42/100) :=
  ⟨div_nonneg r.nn d.pos.le,(div_le_iff₀ d.pos).mpr r.bound⟩

public lemma m0 (r : Ratio j t) :
    1 ≤ p j t*m j t 0 ∧ p j t*m j t 0 ≤ 183/100 := by
  have v := d.fraction r
  constructor <;> linarith [v.1,v.2,d.endpoints.1,d.endpoints.2.1]

public lemma m_lower (l : u ∈ segment j t) :
    m j t 0*(p j t^2-(11/25)*u) ≤ p j t^2*m j t u := by
  have a : MonotoneOn (fun x ↦ p j t^2*m j t x+(11/25)*m j t 0*x) (segment j t) := by
    apply rise
    intro x hx
    exact ⟨_,((m_space j t x).const_mul _).fun_add ((hasDerivAt_id' x).const_mul _),
      by linarith [d.curve _ hx,d.m_anti start hx hx.1]⟩
  have v := a start l l.1
  dsimp at v
  linarith

end Shape

end
end MandelbrotArea.Periods.Doubling
