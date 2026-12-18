module

public import MandelbrotArea.RecordRegion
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

/-!
# Control of the left factor down to three eighths
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

namespace Records
variable {n j l m r : ℕ} {X U V : ℕ → ℝ}

variable {s x y b u : ℝ}


/-- The fourth clause records the improvement at a large negative mark
following a mark at least minus three eighths. -/
public structure Left (s x u : ℝ) : Prop where
  lo : 0 ≤ u
  hi : u ≤ 2
  neg : x < 0 → u ≤ 1
  pos : 0 ≤ x → 1 ≤ u
  large : x ≤ -(9/8) → -(3/8) < x^2-s → u ≤ 3/4

public lemma Left.room (p : 11/8 ≤ s) (e : y = x^2-s) (k : 3/8 ≤ |x|)
    (h : Left s y u) : u ≤ 2*|x| := by
  rcases le_or_gt 1 |x| with m|m
  · linarith only [h.hi,m]
  have j : y < 0 := by nlinarith only [sq_abs x,m,p,e,abs_nonneg x]
  rcases le_or_gt (1/2) |x| with l|l
  · linarith only [h.neg j,l]
  have f : y ≤ -(9/8) := by nlinarith only [sq_abs x,l,p,e,abs_nonneg x]
  have g : -(3/8) < y^2-s := by
    have w : s ≤ 1/4-y := by nlinarith only [sq_abs x,e,l,abs_nonneg x]
    nlinarith only [f,w]
  linarith only [h.large f g,k]

public lemma left_step (k : 3/8 ≤ |x|) (v : |x| ≤ 2) (e : y = x^2-s)
    (a : 0 ≤ u) (j : u ≤ 2*|x|) (g : -(3/8) < y → 1 ≤ u) :
    Left s x (1 + u/(2*x)) := by
  have b : |u/(2*x)| ≤ 1 := by
    rw [abs_div,abs_of_nonneg a,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨l,m⟩ := abs_le.mp b
  refine ⟨by linarith,by linarith,?_,?_,?_⟩
  · exact fun h ↦ add_le_of_nonpos_right (div_nonpos_of_nonneg_of_nonpos a (by linarith))
  · exact fun h ↦ le_add_of_nonneg_right (div_nonneg a (by linarith))
  intro h r
  have w := g (by linarith)
  rw [← le_sub_iff_add_le',div_le_iff_of_neg (by linarith)]
  linarith [(abs_le.mp v).1]

@[expose] public def lead (q : ℕ) (t : ℝ) (l i : ℕ) :=
  total (forward q t) l (i+1) / forward q t i

public lemma lead_start (h : Shadow t q z) (s : l < q) : lead q t l l = 1 := by
  rw [lead,sumLast le_rfl]
  simp [total,forward,D_ne h s]

public lemma lead_step (h : Shadow t q z) (s : j+1 < q) (p : l ≤ j) :
    lead q t l (j+1) = 1 + lead q t l j / (2*mark q (j+1) t) := by
  rw [lead,sumLast (by omega : l ≤ j+1),add_div,forward,div_self (D_ne h s),lead]
  rw [add_comm,forward,D]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

public lemma left_range (h : Shadow t q z) (p : 11/8 ≤ -t) (d : -t ≤ 2)
    (s : i < q) (a : l < i)
    (g : |mark q l t| ≤ |mark q (l+1) t|)
    (b : ∀ j, l < j → j ≤ i → 3/8 ≤ |mark q j t|) :
    Left (-t) (mark q i t) (lead q t l i) := by
  induction i,a using Nat.le_induction with
  | base =>
    rw [lead_step h s le_rfl,lead_start h (by omega)]
    have e : mark q l t = mark q (l+1) t ^ 2 - -t := by
      rw [sub_neg_eq_add,mark_step h (by omega : l < q-1)]
    refine left_step (b _ (by omega) le_rfl) (mark_bound h d s) e zero_le_one ?_
      (fun _ ↦ le_rfl)
    by_contra! k
    nlinarith only [e,p,k,sq_abs (mark q (l+1) t),abs_nonneg (mark q (l+1) t),
      (neg_le_abs (mark q l t)).trans g]
  | succ i m ih =>
    have v := ih (by omega) (fun _ e f ↦ b _ e (by omega))
    rw [lead_step h s (by omega)]
    have e : mark q i t = mark q (i+1) t ^ 2 - -t := by
      rw [sub_neg_eq_add,mark_step h (by omega : i < q-1)]
    have k := b (i+1) (by omega) le_rfl
    apply left_step k (mark_bound h d s) e v.lo (v.room p e k)
    intro w
    apply v.pos
    rcases le_abs.mp (b i m (by omega)) with y|y <;> linarith

public lemma Section.start_bound {w : Row c q}
    (p : Section (tags q w.record.root) l r) (s : r < q)
    (u : t ∈ Icc c w.record.root) (d : l < r) :
    |mark q l t| ≤ |mark q (l+1) t| := by
  rcases l with _|l
  · simp [mark]
  have e := (p.left.resolve_left (by omega)) (l+1) le_rfl d
  have k := lt_of_le_of_ne e (no_coincidence (at_center w.record.hit)
    (Nat.lt_succ_self l) (d.trans s))
  have v := preserve_order w (by omega : l < q) (d.trans s) k u
  have h := (along w u).exists.choose_spec
  rw [mark_step h (by omega : l+1 < q-1),mark_step h (by omega : l < q-1)] at v
  exact abs_le_of_sq_le_sq (by rw [sq_abs]; linarith only [v]) (abs_nonneg _)

public theorem left_sign {w : Row c q} (a : 4 < q)
    (p : Minimum (tags q w.record.root) l i r) (s : r < q)
    (u : t ∈ Icc c w.record.root)
    (b : ∀ j, l < j → j ≤ i → 3/8 ≤ |mark q j t|) :
    0 ≤ total (forward q t) l (i+1) * forward q t i := by
  have h := (along w u).exists.choose_spec
  have e := p.stop
  have v : 0 ≤ lead q t l i := by
    rcases p.start.eq_or_lt with d|d
    · rw [d,lead_start h (by omega)];exact zero_le_one
    exact (left_range h (parameter w a u) (lower_parameter w u)
      (e.trans s) d (p.toSection.start_bound (w := w) s u (d.trans e)) b).lo
  rw [lead,div_nonneg_iff] at v
  rcases v with ⟨g,f⟩|⟨g,f⟩
  · exact mul_nonneg g f
  exact mul_nonneg_of_nonpos_of_nonpos g f

end Records

end
end MandelbrotArea.Rigidity.Segment
