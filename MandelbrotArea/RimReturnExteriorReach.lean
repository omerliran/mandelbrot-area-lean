module

public import MandelbrotArea.RimReturnExteriorTrace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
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
# First visits from a connected set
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

namespace Exterior
open Expansion Envelope Rescaling.Span
open QuadTransfer.Cutoff QuadTransfer.Bands QuadTransfer.Bands.Test
variable {I : Finset ℕ} {U : Set ℂ} {X Z : ℕ → ℂ} {Y : ℕ → ℂ → ℂ}
variable {θ σ M t : ℝ}

@[expose] public def reach (c : ℂ) (r : ℝ) (n : ℕ) :=
  {z : ℂ | ∃ j ≤ n, (quad c)^[j] z ∈ ball 0 r}

public lemma reach_open (c : ℂ) (r : ℝ) (n : ℕ) : IsOpen (reach c r n) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨j,l,u⟩
  exact Filter.mem_of_superset ((iterate_entire c j z (mem_univ _)).continuousAt
    (isOpen_ball.mem_nhds u)) fun _ t ↦ ⟨j,l,t⟩

public lemma reach_ball (c : ℂ) (r : ℝ) (n : ℕ) : ball (0:ℂ) r ⊆ reach c r n :=
  fun _ t ↦ ⟨0,Nat.zero_le _,t⟩

public lemma reach_mono (c : ℂ) (r : ℝ) (t : i ≤ n) : reach c r i ⊆ reach c r n :=
  fun _ ⟨j,l,p⟩ ↦ ⟨j,l.trans t,p⟩

/-- Landing through any branch that stays outside the half-sized disk. -/
@[expose] public def Extended (c : ℂ) (r : ℝ) :=
  ∀ {z : ℂ} {k : ℕ}, Periods.Backward.Clear c z k (r/2) →
    ‖(quad c)^[k] z‖ ≤ 2*r → ∃ ψ, CentralInverse c k (100*r) ψ ∧ ψ ((quad c)^[k] z) = z

public lemma Extended.thin (e : Extended c r) (p : 0 < r) (h : IsPreconnected S)
    (l : 0 < j) (a : Periods.Backward.Clear c z j (r/2))
    (v : z ∈ S) (d : MapsTo ((quad c)^[j]) S (ball 0 (2*r))) (u : x ∈ S) (t : y ∈ S) :
    ‖x‖ ≤ (121/100)*‖y‖ := by
  obtain ⟨ψ,H,b⟩ := e a (mem_ball_zero_iff.mp (d v)).le
  have Z := trace H (by linarith only [p]) h v b d
  have D (q) (w : q ∈ S) : 50*‖(quad c)^[j] q‖ ≤ 100*r := by
    linarith only [mem_ball_zero_iff.mp (d w)]
  have X := (normalized H l (D _ u)).1
  have Y := (normalized H l (D _ t)).2
  rw [Z _ u] at X
  rw [Z _ t] at Y
  linarith only [X,Y]

public lemma first_visit (p : 0 < r) (a : S.Nonempty)
    (o : ∀ z ∈ S, r ≤ ‖z‖) (w : S ⊆ reach c r n) :
    ∃ j : ℕ, 0 < j ∧ j ≤ n ∧
      (∀ z ∈ S, Periods.Backward.Clear c z j (r/2)) ∧
      ∃ x ∈ S, (quad c)^[j] x ∈ ball 0 r ∧
        (quad c)^[j] '' S ⊆ reach c r (n-j) := by
  classical
  obtain ⟨z,v⟩ := a
  obtain ⟨k,l,m⟩ := w v
  have h : ∃ i, ∃ x ∈ S, (quad c)^[i] x ∈ ball 0 r := ⟨k,z,v,m⟩
  let j := Nat.find h
  obtain ⟨x,t,y⟩ := Nat.find_spec h
  have f (b : ℕ) (u : b < j) (q : ℂ) (d : q ∈ S) :
      r ≤ ‖(quad c)^[b] q‖ :=
    le_of_not_gt fun e ↦ Nat.find_min h u ⟨q,d,mem_ball_zero_iff.mpr e⟩
  refine ⟨j,?_,(Nat.find_min' h (show ∃ x ∈ S, (quad c)^[k] x ∈ ball 0 r from
    ⟨z,v,m⟩)).trans l,fun t u i b ↦ (half_lt_self p).le.trans (f i b t u),x,t,y,?_⟩
  · by_contra! d
    change (quad c)^[j] x ∈ _ at y
    rw [Nat.eq_zero_of_le_zero d,iterate_zero_apply] at y
    exact (o x t).not_gt (mem_ball_zero_iff.mp y)
  rintro _ ⟨a,b,rfl⟩
  obtain ⟨i,u,h₀⟩ := w b
  have d : j ≤ i := Nat.find_min' h ⟨a,b,h₀⟩
  exact ⟨i-j,by omega,by rw [← iterate_add_apply,Nat.sub_add_cancel d];exact h₀⟩

end Exterior

end FullPull
end Landing

end
end MandelbrotArea.Periods.Ramified
