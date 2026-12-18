module

public import MandelbrotArea.LandingReal
public import MandelbrotArea.RadicalEndpoints
public import MandelbrotArea.RouteContinuous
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
# Matching the real radical orbit at a first obstruction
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

open Renorm.RealBounds Segment.Radical
variable {s t d₀ : ℝ} {σ : ℕ → ℝ}

public lemma radical_steps (e : Signs σ) (b : valid σ n t) :
    (quad (t:ℂ))^[n] (pull σ n t) = 0 := by
  induction n with
  | zero => simp [Segment.Radical.pull]
  | succ n ih =>
    have z : quad (t:ℂ) ↑(pull σ (n+1) t) = ↑(pull σ n t) := by
      rw [quad,← Complex.ofReal_pow,← Complex.ofReal_add,← pull_eq e (b n (by omega))]
    rw [iterate_succ_apply,z]
    exact ih (fun i l ↦ b i (by omega))

public lemma real_disk (h : (s:ℂ) ∈ ball (t:ℂ) R) :
    MapsTo Complex.ofReal (uIcc t s) (ball t R) := by
  intro u l
  simp only [mem_ball,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    at h ⊢
  rw [abs_lt] at h ⊢
  rcases mem_uIcc.mp l with e|e <;> constructor <;> linarith [e.1,e.2,h.1,h.2]

/-- The same prescribed signs identify any tail of the chosen preimage,
all the way along the real part of its disk up through the designated center. -/
public theorem real_value (h : Row t q) (p : Pull (t:ℂ) R i f)
    (v : i < q) (y : f t = ↑(Segment.mark q i t))
    (b : (s:ℂ) ∈ ball (t:ℂ) R) (r : s ≤ h.record.root) :
    f s = ↑(pull (word h.record.root q) i s) := by
  refine Route.identify isPreconnected_uIcc Complex.continuous_ofReal.continuousOn
    (Complex.continuous_ofReal.comp (pull_continuous (word h.record.root q) i)).continuousOn
    (real_disk b) p ?_ left_mem_uIcc ?_ _ right_mem_uIcc
  · intro x m
    have u : x ≤ h.record.root := m.2.trans (max_le h.record.leg.lt.le r)
    refine radical_steps (word_signs _ _) (fun j l ↦ ?_)
    rcases u.eq_or_lt with g|g
    · subst x
      exact (Segment.Radical.center h.record.hit).1 j (by omega)
    exact full h.record.hit g j (by omega)
  exact y.trans (congrArg Complex.ofReal (match_pull h v).symm)

public lemma real_contact (h : Row t q) (p : Pull (t:ℂ) R i f)
    (v : i < q) (y : f t = ↑(Segment.mark q i t))
    (b : (s:ℂ) ∈ ball (t:ℂ) R) (e : f s = s) :
    h.record.root < s ∨ h.record.root = s ∧ i+1 = q := by
  rcases lt_or_ge h.record.root s with u|u
  · exact Or.inl u
  have l := Complex.ofReal_injective ((real_value h p v y b u).symm.trans e)
  rcases u.eq_or_lt with g|g
  · refine Or.inr ⟨g.symm,?_⟩
    subst s
    by_contra d
    exact (Segment.Radical.center h.record.hit).1 i (by omega) |>.ne l.symm
  exact ((full h.record.hit g i v).ne l.symm).elim

public lemma shadow_at (_h : Row t q) (k : Shadow t q (quad t z))
    (p : 0 < j) (v : j+i=q) :
    (quad (t:ℂ))^[j] z = ↑(Segment.mark q i t) := by
  have l : j ≤ q := by omega
  rw [Segment.identify k (by omega),show q-i=j by omega,k.coe p l,
    ← iterate_succ_apply,show (j-1).succ=j by omega]

public lemma real_distance (h : Row t q) :
    dist (t:ℂ) (h.record.root:ℂ) = h.record.root-t := by
  rw [dist_comm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr h.record.leg.lt)]

/-- Including the center in a disk of continuation forces the branch
itself to vanish there. The marked root would then be ramified. -/
public theorem reach_le (h : Row t q) (k : Shadow t q (quad t z)) :
    reach t z q ≤ h.record.root-t := by
  have v := h.pos
  have e : (quad (t:ℂ))^[q] z = 0 := by
    rw [← Nat.sub_add_cancel v,iterate_succ_apply,k.ends]
  by_contra! u
  obtain ⟨r,b,m⟩ := exists_between u
  obtain ⟨F,d,a⟩ := regular_of_lt h.infinite.infinite v e m
  have l : (h.record.root:ℂ) ∈ ball (t:ℂ) r :=
    mem_ball.mpr (by rw [dist_comm,real_distance h];exact b)
  have f : Pull (t:ℂ) r (q-1) (fun t ↦ quad t (F t)) :=
    Pull.forward (by rwa [Nat.sub_add_cancel v])
  have y := real_value h f (by omega) (by rw [a];exact shadow_at h k one_pos (by omega))
    l le_rfl
  rw [(Segment.Radical.center h.record.hit).2] at y
  have ne : F h.record.root ≠ 0 := d.simple_root v l
  exact (pow_ne_zero 2 ne) (add_right_cancel (y.trans (zero_add _).symm))

public theorem real_first (h : Row t q) (k : Shadow t q (quad t z))
    (a : Stops t z q H) (r : (central H).val.im = 0) :
    (central H).val = ↑h.record.root ∧ period H = q ∧
    reach t z q = h.record.root-t := by
  obtain ⟨R,j,i,F,b,p,v,m,d,y,l⟩ := a.data
  let s := (central H).val.re
  have u : (s : ℂ) = (central H).val := Complex.ext rfl (by simp [r])
  have e : dist (t:ℂ) (s:ℂ) = reach t z q := by rw [u,a.dist_eq]
  have w := real_contact h d (by omega) (y.trans (shadow_at h k p v))
    (s:=s) (mem_ball.mpr (by rwa [dist_comm,e])) (by rw [u];exact l)
  have f : s ≤ h.record.root := by
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at e
    linarith only [(neg_le_abs (t-s)),reach_le h k,e]
  obtain ⟨g,j₀⟩ := w.resolve_left f.not_gt
  have E := u.symm.trans (congrArg Complex.ofReal g.symm)
  refine ⟨E,m.trans j₀,?_⟩
  rw [← a.dist_eq,E,real_distance h]

end Landing

end
end MandelbrotArea.Periods.Ramified
