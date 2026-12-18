module

public import MandelbrotArea.ReflectedContact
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
# The deepest analytic inverse of a real precritical orbit and its first obstruction
-/

open Set Filter Function Metric MandelbrotArea.Periods
open scoped Topology Real

namespace MandelbrotArea.Rigidity.Segment
noncomputable section


open Renorm Renorm.RealBounds
variable {a c t k K : ℝ} {q i : ℕ} {z : ℂ}

open Renorm.Visits.Punctures.Contacts Schottky
open scoped ComplexConjugate
variable {R r b y : ℝ} {n j m : ℕ} {g : ℂ → ℂ} {u : ℂ}

open Route
variable {S : ℝ}

/-- The inverse mark at depth i has a continuation, and that continuation
takes the diagonal value somewhere on its disk. -/
@[expose] public def Touch (q i : ℕ) (t R : ℝ) (z : ℂ) :=
  z ∈ ball (t:ℂ) R ∧ ∃ g, Pull t R i g ∧ g t = (mark q i t:ℂ) ∧ g z = z

public theorem marked_drop (w : Row c q) (l : t ∈ Icc c w.record.root)
    (b : i+j ≤ q-1) :
    (quad (t:ℂ))^[j] (mark q (i+j) t) = (mark q i t:ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc,iterate_succ_apply,quad,← Complex.ofReal_pow,← Complex.ofReal_add,
      ← mark_step (mark_shadow w l) (i:=i+j) (by omega)]
    exact ih (by omega)

public theorem Touch.deepest (w : Row c q) (l : t ∈ Icc c w.record.root)
    (h : Touch q i t R z) (b : j ≤ q-1) (e : R ≤ S)
    (k : Pull t S j g) (a : g t = (mark q j t:ℂ)) : j ≤ i := by
  by_contra! v
  obtain ⟨m,f,o,d,y⟩ := h
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le v.le
  have r := restrict k (ball_subset_ball e)
  have u : Pull t R i (Rigidity.point g p) := by
    simpa only [Nat.add_sub_cancel] using Rigidity.marks r (Nat.le_add_left p i)
  have s : f t = Rigidity.point g p t := by
    rw [d,Rigidity.point,a,marked_drop w l b]
  have q' : f z = Rigidity.point g p z :=
    Route.identify (β:=id) (convex_ball (t:ℂ) R).isPreconnected continuousOn_id
      u.ana.continuousOn (mapsTo_id _) o u.ends (mem_ball_self (pos_of_mem_ball m)) s _ m
  exact r.off_value (by omega : 0 < p) (Nat.le_add_left p i) m (q'.symm.trans y)

public theorem Touch.location (w : Row c q) (l : t ∈ Icc c w.record.root)
    (h : Touch q i t R z) (b : i < q-1) (u : R ≤ 2) :
    Visits.FirstHit z i ∧
    ((∃ x : ℝ, z = x ∧ w.record.root < x) ∨
      (conj z ≠ z ∧ R ≤ reach*dist z t ∧ Touch q i t R (conj z))) := by
  obtain ⟨m,g,k,d,e⟩ := h
  have a := Marked.first_hit k m e
  have p := pos_of_mem_ball m
  have y : conj (g t) = g t := by rw [d,Complex.conj_ofReal]
  refine ⟨a,?_⟩
  by_cases r : conj z = z
  · have j := congrArg Complex.im r
    rw [Complex.conj_im] at j
    have f : z = (z.re:ℂ) := Complex.ext rfl (by rw [Complex.ofReal_im];linarith)
    have q' := real_direction p k y (by rw [d,Complex.ofReal_re];exact mark_above w l b)
      (b:=z.re) (by rwa [← f]) (by rwa [← f])
    exact .inl ⟨z.re,f,later w l b q' (by rw [← f]; exact a.hit)⟩
  exact .inr ⟨r,contact_shell p u k y m e r,reflected_ball _ m,g,k,d,
    (reflected_root p k y m).trans (congrArg (conj : ℂ → ℂ) e)⟩

end
end MandelbrotArea.Rigidity.Segment
