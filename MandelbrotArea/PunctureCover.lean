module

public import MandelbrotArea.PunctureCount
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Ray.Schwarz.Mobius
import Ray.Schwarz.SchwarzPick
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Bounding the distortion of an entire inverse chart

The chart is covered in normalized coordinates by finitely many small
disks. Each piece belongs to a pullback of a disk of half the original
radius. These larger disks still fit with the required margin.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Recurrence
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

public lemma inside (h : Guard U y r) (s : Cover c y n r g) (m : x ∈ g '' disk) :
    (quad c)^[n] x ∈ U := by
  obtain ⟨w,p,rfl⟩ := m
  exact h.2 (ball_subset_ball (by linarith [h.1] : r ≤ 2*r) (s.target p))

public theorem comparison {I : Finset ↥(closedBall (0:ℂ) 1)} (d : Net I)
    (t : UniformAt c U n) (h : Guard U y r) (p : Pullback c y n r g)
    (e : (quad c)^[n] b ∉ U) (m : x ∈ g '' disk) (a : z ∈ g '' disk) :
    dist x b ≤ 10^I.card * dist z b := by
  let A (i : ↥I) := disk ∩ ball i.val.val (1/8192)
  let F (i : ↥I) := g '' A i
  have k := (convex_ball (0:ℂ) (1:ℝ)).isPreconnected.image g p.ana.continuousOn
  have u : b ∉ g '' disk := fun j ↦ e (inside h (plain p) j)
  rw [← Fintype.card_coe]
  apply count F k _ _ u m a
  · rintro _ ⟨w,l,rfl⟩
    obtain ⟨i,v⟩ := d w l
    exact ⟨i,w,⟨l,mem_ball.mpr v⟩,rfl⟩
  intro i x hx z hz
  have j := h.shrink (mem_closedBall_zero_iff.mp i.val.property)
  have q : MapsTo ((quad c)^[n]) (F i) (ball (y+(r:ℂ)*i.val.val) (r/2/4096)) := by
    rintro _ ⟨w,⟨l,v⟩,rfl⟩
    rw [p.solves _ l]
    exact scale h.1 (mem_ball.mp v)
  obtain ⟨G,s,v⟩ := t _ _ j x (ball_subset_ball
    (by linarith [h.1] : r/2/4096 ≤ r/2) (q hx))
  have l : IsPreconnected (A i) := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  exact s.compare (l.image g (p.ana.continuousOn.mono inter_subset_left)) q ⟨_,hx,v⟩
    (fun a ↦ e (inside j s a)) hx hz

/-- A separation condition needed only when a second encounter with
the critical value is possible. -/
@[expose] public def Obstruction (c : ℂ) (U : Set ℂ) (N : ℕ) :=
  ∀ n : ℕ, ∀ S : Set ℂ, IsPreconnected S → c ∈ S → ∀ i, critical (i+1) c ∈ S →
    ∃ b, (quad c)^[n] b ∉ U ∧ ∃ x ∈ S, ∃ z ∈ S, 10^N * dist z b < dist x b

public theorem uniform {I : Finset ↥(closedBall (0:ℂ) 1)} (d : Net I)
    (k : Obstruction c U I.card) (n : ℕ) : UniformAt c U n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y r h x j
    cases n with
    | zero => exact initial h.1 j
    | succ n =>
      rw [iterate_succ_apply] at j
      obtain ⟨g,s,v⟩ := ih n (Nat.lt_succ_self _) _ _ h _ j
      by_cases p : c ∈ g '' disk
      · rcases s.form with a|⟨⟨l,b,i,L,f,t,u,w⟩,_⟩
        · exact folded a p v
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
        have o : critical (l+1) c ∈ f '' disk := by rw [critical_eq]; exact w p
        have a : IsPreconnected (f '' disk) :=
          (convex_ball _ _).isPreconnected.image f t.ana.continuousOn
        obtain ⟨z,e,x,m,y,j,r⟩ := k i _ a u l o
        exact (r.not_ge (comparison d (ih _ (Nat.lt_succ_of_le L)) h t e m j)).elim
      exact s.regular p v

end
end MandelbrotArea.Periods.Renorm.Recurrence
