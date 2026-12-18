module

public import MandelbrotArea.LandingInterval
public import MandelbrotArea.CollisionScales
public import MandelbrotArea.RecordSections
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
# A real contact can only occur at a record minimum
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

open Renorm.RealBounds
open MandelbrotArea.Rigidity.Segment.Records
open scoped ComplexConjugate
variable {s t d₀ : ℝ}

public lemma different (p : Pull c R i f) (a : u ∈ ball c R)
    (l : 0 < j) (v : j ≤ i) :
    Rigidity.point f j u ≠ f u := by
  intro e
  have d : (quad u)^[i-j] (f u) ≠ 0 := p.simple_root (by omega) a
  apply d
  have t := (Rigidity.marks p v).ends _ a
  rwa [e] at t

public lemma starts_below (p : Pull t R i f) (b : (s:ℂ) ∈ ball (t:ℂ) R)
    (e : f s = s) (v : 0 < j) (l : j ≤ i) :
    (f s).re < (Rigidity.point f j s).re := by
  obtain _|j := j
  · omega
  have a := p.simple_root (show j < i by omega) b
  have g : Rigidity.point f j s = ↑(Q s (j+1)) := by
    rw [coe_Q,iterate_succ_apply]
    change (quad (s:ℂ))^[j] (f s) = _
    rw [e]
    simp [quad]
  have u : Q s (j+1) ≠ 0 := by
    intro k
    exact a (by rw [g,k,Complex.ofReal_zero])
  have d : Rigidity.point f (j+1) s = quad s (Rigidity.point f j s) :=
    iterate_succ_apply' _ _ _
  rw [d,g,e,quad,← Complex.ofReal_pow,← Complex.ofReal_add,
    Complex.ofReal_re,Complex.ofReal_re]
  exact lt_add_of_pos_left _ (sq_pos_of_ne_zero u)

public lemma earlier_mark (h : Row t q) (e : f t = ↑(Segment.mark q i t))
    (v : i < q) (l : j ≤ i) :
    Rigidity.point f j t = ↑(Segment.mark q (i-j) t) := by
  have x := Segment.marked_drop h (left_mem_Icc.mpr h.record.leg.lt.le)
    (i:=i-j) (j:=j) (by omega)
  rw [Nat.sub_add_cancel l] at x
  change (quad (t:ℂ))^[j] (f t) = _
  rwa [e]

/-- An obstruction on the real axis is at a strict record of the given
backward orbit, even if the period of the obstruction is smaller. -/
public theorem real_record (h : Row t q) (v : i < q) (k : Segment.Touch q i t R s) :
    Low (tags q t) i := by
  obtain ⟨b,f,p,e,m⟩ := k
  have l : t < s := h.record.leg.lt.trans_le
    ((real_contact h p v e b m).elim LT.lt.le (fun a ↦ a.1.le))
  have g : MapsTo Complex.ofReal (Icc t s) (ball t R) := by
    rw [← uIcc_of_le l.le]
    exact real_disk b
  have r := pos_of_mem_ball b
  intro a y
  let j := i-a
  have d : j ≤ i := Nat.sub_le _ _
  have u : 0 < j := Nat.sub_pos_of_lt y
  have x : Rigidity.point f j t = ↑(Segment.mark q a t) := by
    rw [earlier_mark h e v d,Nat.sub_sub_self y.le]
  have w := Rigidity.marks p d
  let B (z : ℝ) := (Rigidity.point f j z).re - (f z).re
  have cont : ContinuousOn B (Icc t s) :=
    (Complex.continuous_re.comp_continuousOn
      (w.ana.continuousOn.comp Complex.continuous_ofReal.continuousOn g)).sub
    (Complex.continuous_re.comp_continuousOn
      (p.ana.continuousOn.comp Complex.continuous_ofReal.continuousOn g))
  have lt : 0 < B s := sub_pos.mpr (starts_below p b m u d)
  suffices 0 < B t by
    simpa [B,e,x,tags] using this
  by_contra! neg
  obtain ⟨z,tz,wz⟩ := intermediate_value_Icc l.le cont
    (show (0 : ℝ) ∈ Icc (B t) (B s) from ⟨neg,lt.le⟩)
  exact different p (g tz) u d <| calc
    _ = _ := (Segment.real_root r w (by rw [x,Complex.conj_ofReal]) (g tz)).symm
    _ = _ := congrArg Complex.ofReal (sub_eq_zero.mp wz)
    _ = _ := Segment.real_root r p (by rw [e,Complex.conj_ofReal]) (g tz)

end Landing

end
end MandelbrotArea.Periods.Ramified
