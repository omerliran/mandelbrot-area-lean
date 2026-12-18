module

public import MandelbrotArea.RimReturnGapCritical
import Ray.Analytic.Log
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
# A terminal inverse up to its first encountered critical value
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

namespace Gap
variable {a₀ : ℂ} {I : Finset ℕ}

/-- The last shrinking step in a pull from an orbit endpoint.
The shorter inverse already extends beyond this radius, and
its value at the obstruction point is c. -/
@[expose] public def StopsAt (c x y : ℂ) (n : ℕ) (r : ℝ) :=
  ∃ m < n, ∃ R g v, Expansion.Pullback c y m R g ∧ g 0 = (quad c)^[n-m] x ∧
    v ∈ disk ∧ g v = c ∧ r = R * ‖v‖

public theorem first_circle (p : 0 < R) (t : mulAt c x n ≠ 0) (e : (quad c)^[n] x = y) :
    ∃ r ≤ R, Backward.Inverse c y x n r ∧ (r = R ∨ StopsAt c x y n r) := by
  induction n generalizing x with
  | zero =>
    rw [iterate_zero_apply] at e
    subst x
    exact ⟨R,le_rfl,Backward.trivial_inverse _ p,Or.inl rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply] at e
    have b := point_nonzero t 0 (Nat.succ_pos _)
    change x ≠ 0 at b
    have z : mulAt c (quad c x) n ≠ 0 := by
      rw [NeutralCycle.weight_add c x n 1] at t
      exact left_ne_zero_of_mul t
    obtain ⟨r,l,⟨g,h,u⟩,w⟩ := ih z e
    by_cases a : c ∈ g '' disk
    · obtain ⟨v,m,f⟩ := a
      have k : 0 < ‖v‖ := by
        rw [norm_pos_iff]
        rintro rfl
        rw [u,quad,add_eq_right] at f
        exact (pow_ne_zero 2 b) f
      have q := mem_ball_zero_iff.mp m
      have M : c ∉ Backward.restrict g ‖v‖ '' disk := by
        rintro ⟨y,j,d⟩
        have A := Backward.inner k j
        have B := h.inj (mem_ball_zero_iff.mpr (A.trans q)) m (d.trans f.symm)
        exact A.ne (congrArg norm B)
      refine ⟨r*‖v‖,(mul_lt_of_lt_one_right h.pos q).le.trans l,
        Backward.advance (Backward.narrow h k q) (by simpa [Backward.restrict] using u) M,
        Or.inr ⟨n,Nat.lt_succ_self _,r,g,v,h,?_,m,f,rfl⟩⟩
      rwa [show n+1-n=1 by omega,iterate_one]
    refine ⟨r,l,Backward.advance h u a,?_⟩
    rcases w with y|⟨m,l,S,F,v,H,y,M,E,T⟩
    · exact Or.inl y
    exact Or.inr ⟨m,by omega,S,F,v,H,by rw [show n+1-m=n-m+1 by omega,
      iterate_succ_apply,y],M,E,T⟩

public lemma stop_distance (h : Expansion.Pullback c y m R g) (u : v ∈ disk) (e : g v = c) :
    dist (critical m c) y = R * ‖v‖ := by
  have J := h.solves v u
  rw [e,← critical_eq] at J
  rw [J,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg h.pos.le]

public theorem obstruction (s : NoShort c n) (p : 0 < R)
    (u : ¬ Backward.Inverse c (critical n c) c n R) :
    ∃ m < n, ∃ r f g v, r*‖v‖ ≤ R ∧ Expansion.Pullback c (critical n c) m r g ∧
      g 0 = critical (n-m) c ∧ v ∈ disk ∧ g v = c ∧
      Expansion.Pullback c (critical n c) n (r*‖v‖) f ∧ f 0 = c := by
  obtain ⟨r,b,F,q⟩ := first_circle p (show mulAt c c n ≠ 0 from s.nonzero) (critical_eq n c).symm
  rcases q with rfl|⟨m,l,t,g,v,h,z,w,j,E⟩
  · exact (u F).elim
  obtain ⟨f,a,k⟩ := F
  rw [E] at a
  refine ⟨m,l,t,f,g,v,E ▸ b,h,by rw [z,critical_eq],w,j,a,k⟩

end Gap

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
