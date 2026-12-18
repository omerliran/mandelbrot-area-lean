module

public import MandelbrotArea.RegularCritical
public import MandelbrotArea.FiniteDiameters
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
# Expansion at regular targets adjacent to a shrinking disk

A disk meeting the Julia set has shrinking pullbacks if the disk
admits the one-passage charts. Within that disk each target away
from the postcritical closure is uniformly expanding at large depths.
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

open Contraction

public theorem Shield.local_at (h : Shield c U) (b : y ∈ frontier (body c)) :
    ∃ r, 0 < r ∧ Shrinks c y r := by
  obtain ⟨r,p,k⟩ := h.all_charts y
  have u : 0 < r/4096 := by positivity
  obtain ⟨t,a,f⟩ := escape_near b u
  refine ⟨r/4096,u,fun ε v ↦ ?_⟩
  filter_upwards [(region h.mem).large h.mem f (2*r/ε) (by positivity)] with n s S h l x j z d
  obtain ⟨g,q,m⟩ := k n x (ball_subset_ball (by linarith : r/4096 ≤ r) (l j))
  exact q.diameter a h l ⟨x,j,m⟩ v s j d

public lemma disjoint_disk (h : x ∉ closure (post c)) :
    ∃ r, 0 < r ∧ misses c x r := by
  obtain ⟨r,p,a⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl _ h
  exact ⟨r,p,fun i m ↦ a m (subset_closure ⟨i,rfl⟩)⟩

public lemma near_large (h : Shrinks c y R) (m : x ∈ ball y R)
    (v : x ∉ closure (post c)) : Large c x := by
  obtain ⟨r,p,a⟩ := disjoint_disk v
  obtain ⟨δ,t,k⟩ := Metric.isOpen_iff.mp isOpen_ball _ m
  let L := min δ r
  have q : 0 < L := lt_min t p
  have w : misses c x L := fun i j ↦ a i (ball_subset_ball (min_le_right _ _) j)
  have f : ball x L ⊆ ball y R := (ball_subset_ball (min_le_left _ _)).trans k
  intro B d
  filter_upwards [h (L/(2*B)) (by positivity)] with n u z e
  obtain ⟨g,G,b⟩ := pullback q w e
  have l : MapsTo ((quad c)^[n]) (g '' disk) (ball y R) := by
    rintro _ ⟨v,i,rfl⟩
    apply f
    rw [G.solves _ i,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_of_nonneg q.le]
    exact mul_lt_of_lt_one_right q (mem_ball_zero_iff.mp i)
  have o := u _ ((convex_ball _ _).isPreconnected.image g G.ana.continuousOn) l
  have j : MapsTo g disk (closedBall (g 0) (L/(2*B))) :=
    fun _ a ↦ mem_closedBall.mpr (o _ (mem_image_of_mem _ a) _
      (mem_image_of_mem _ Charts.center_mem)).le
  have s := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun y m ↦ (G.ana y m).differentiableAt.differentiableWithinAt) j one_pos
  rw [div_one,le_div_iff₀ (by positivity)] at s
  have e := G.slope Charts.center_mem
  rw [b] at e
  by_contra! t
  linarith [mul_le_mul_of_nonneg_right t (norm_nonneg (deriv g 0))]

end
end MandelbrotArea.Periods.Renorm.Recurrence
