module

public import MandelbrotArea.ZeroLabels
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
import Ray.Koebe.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Ray.Analytic.Log
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Moving marks whose graphs avoid the parameter diagonal

Allow a finite set of contacts with moving roots at the last
depth. At a fixed parameter, at most that many roots need to be
removed from the list of punctures avoided during motion.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Visits
noncomputable section


variable {c x z y : ℂ} {g f : ℂ → ℂ} {n q i j k m p : ℕ} {R r B L C A : ℝ}
open Expansion Julia Envelope Recurrence

open Susceptibility
variable {H : ↑components}

open MeasureTheory

open Contraction
variable {v w : ℂ} {δ t : ℝ} {l : ℕ}

open Rigidity
namespace Punctures
variable {a b u : ℂ} {D K : ℝ} {S : Set (ℂ → ℂ)} {Y Z W : ℂ → ℂ}

open Schottky

public structure Few (b : ℂ) (R : ℝ) (n q : ℕ) : Prop where
  free : clear b R n
  level : ∃ I : Finset ℂ, I.card ≤ q ∧ ∀ t ∈ ball b R, critical n t = 0 → t ∈ I

@[expose] public def quiet (b : ℂ) (R : ℝ) (n : ℕ) (g Y : ℂ → ℂ) :=
  {Z ∈ marks b R n g Y | Z = 0 ∨ ∀ t ∈ ball b R, coord g Y id t ≠ Z t}

public lemma Basis.restricted (h : Basis b R n g Y) (k : ∀ t ∈ ball b R, t ≠ Y t) :
    Frame (quiet b R n g Y) b R := by
  refine ⟨⟨h.zero,Or.inl rfl⟩,⟨h.one,Or.inr ?_⟩,fun Z u ↦ h.frame.ana _ u.1,
    fun _ p ↦ (h.fixed p).mono (fun _ y ↦ y.1)⟩
  intro t p e
  exact k t p (sub_left_inj.mp ((div_eq_one_iff_eq (h.sub p)).mp e))

public theorem Few.labels (s : Few b R n q) (h : Basis b R n g Y) (k : c ∈ ball b R)
    (p : a ∈ ball b R) (d : g a = a) :
    Labels (quiet b R n g Y) c (g c) (Y c-g c) n q := by
  classical
  obtain ⟨I,m,v⟩ := s.level
  let name := fun t ↦ invFunOn (fun Z : ℂ → ℂ ↦ Z t) (marks b R n g Y) (coord g Y id t)
  let trace := fun t ↦ g c+(Y c-g c)*name t c
  refine ⟨h.sub k,(h.labels k).one,I.image trace,Finset.card_image_le.trans m,?_⟩
  intro i l z t
  obtain ⟨Z,r,e⟩ := h.label k ⟨i,l,t⟩
  have u : z = g c+(Y c-g c)*Z c := by
    rw [e,mul_div_cancel₀ _ (h.sub k),add_sub_cancel]
  by_cases y : ∃ w ∈ ball b R, coord g Y id w = Z w
  · obtain ⟨w,b',j⟩ := y
    obtain ⟨zOutside,i',l',f,t',o⟩ := r
    have c' : z = f c := by
      rw [u,o k,coord,mul_div_cancel₀ _ (h.sub k),add_sub_cancel]
    have a' : w = f w := h.same b' (j.trans (o b'))
    have z' : critical i' w = 0 := by
      rw [critical_eq]
      exact (congrArg ((quad w)^[i']) a').trans (t'.ends _ b')
    have x : i' = n := l'.eq_or_lt.resolve_right (fun y ↦ s.free _ b' _ y z')
    subst i'
    have w' : i = n := by
      apply l.eq_or_lt.resolve_right
      intro y
      exact depth_lt s.free k y le_rfl t (by rw [c']; exact t'.ends _ k)
    refine Or.inl ⟨w',Finset.mem_image.mpr ⟨w,v _ b' z',?_⟩⟩
    have t₀ : name w = Z := by
      unfold name
      rw [j]
      exact (h.fixed b').leftInvOn_invFunOn ⟨zOutside,_,l',f,t',o⟩
    unfold trace
    rw [t₀,← u]
  push Not at y
  refine Or.inr ⟨Z,⟨r,Or.inr y⟩,?_,u⟩
  intro j
  apply y _ p
  rw [j,Pi.zero_apply,coord,id_eq,d,sub_self,zero_div]

end Punctures

end
end MandelbrotArea.Periods.Renorm.Visits
