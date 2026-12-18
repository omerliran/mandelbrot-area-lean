module

public import MandelbrotArea.InteriorExpansion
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
# Uniform shrinking in the nonrecurrent case

Outside the bounded-orbit set the target disk can miss the whole
postcritical orbit. At every other point the single-passage theorem
applies. The empty-interior theorem now supplies escaping test values
in every such disk.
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

public lemma free (p : 0 < r) (m : misses c y r) (h : (quad c)^[n] x ∈ ball y r) :
    ∃ g, Cover c y n r g ∧ x ∈ g '' disk := by
  induction n generalizing x with
  | zero => exact initial p h
  | succ n ih =>
    rw [iterate_succ_apply] at h
    obtain ⟨g,d,u⟩ := ih h
    refine d.regular ?_ u
    rintro ⟨z,a,e⟩
    have t := d.target a
    rw [e,← critical_eq] at t
    exact m _ t

namespace Shield

variable (s : Shield c U)
include s

public theorem all_charts (y : ℂ) :
    ∃ r, 0 < r ∧ ∀ n x, (quad c)^[n] x ∈ ball y r →
      ∃ g, Cover c y n r g ∧ x ∈ g '' disk := by
  by_cases v : y ∈ body c
  · obtain ⟨r,j⟩ := s.guard v
    exact ⟨r,j.1,fun n ↦ s.uniform n _ _ j⟩
  obtain ⟨r,p,m⟩ := (region s.mem).empty v
  exact ⟨r,p,fun _ _ ↦ free p m⟩

public theorem shrinking (e : interior (body c) = ∅) : Shrinking c := by
  refine ⟨s.mem,fun y ↦ ?_⟩
  obtain ⟨r,p,k⟩ := s.all_charts y
  have u : 0 < r/4096 := by positivity
  obtain ⟨w,v,m⟩ := (interior_eq_empty_iff_dense_compl.mp e).exists_mem_open isOpen_ball
    (show (ball y (r/4096)).Nonempty from ⟨y,mem_ball_self u⟩)
  refine ⟨r/4096,u,fun ε t ↦ ?_⟩
  filter_upwards [(region s.mem).large s.mem v (2*r/ε) (by positivity)] with n s S h a x j z b
  obtain ⟨g,d,l⟩ := k n x (ball_subset_ball (by linarith : r/4096 ≤ r) (a j))
  exact d.diameter m h a ⟨x,j,l⟩ t s j b

end Shield

public theorem Control.shrinking (s : Control c U) : Shrinking c :=
  s.toShield.shrinking s.no_interior

end
end MandelbrotArea.Periods.Renorm.Recurrence
