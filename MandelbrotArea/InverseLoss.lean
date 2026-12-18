module

public import MandelbrotArea.CriticalRecurrence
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Distortion loss at a univalent return

The cost in target radius of a critical encounter can be taken
proportional to the inverse derivative at the critical value.
This is a shrinking-neighborhood estimate for the quadratic map.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

public lemma short_growth (a : AnalyticOnNhd ℂ g disk) (u : InjOn g disk)
    (h : ‖z‖ ≤ 1/64) : 32*dist (g z) (g 0) ≤ ‖deriv g 0‖ := by
  have t := Univalent.growth a u (show ‖z‖ < 1 by linarith)
  rw [← dist_eq_norm,le_div_iff₀ (by nlinarith : 0 < (1-‖z‖)^2)] at t
  have k : 1/2 ≤ (1-‖z‖)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg (deriv g 0)),
    mul_le_mul_of_nonneg_right k (dist_nonneg (x:=g z) (y:=g 0))]

public lemma one_loss (a : AnalyticOnNhd ℂ g disk) (u : InjOn g disk)
    (h : ‖z‖ ≤ 1/64) (p : v ∈ disk) :
    (1-‖v‖)*dist (g z) (g v) ≤ 3*‖deriv g v‖ := by
  have l := mem_ball_zero_iff.mp p
  obtain ⟨q,r⟩ := Univalent.reverse_growth a u l
  rw [← dist_eq_norm] at q
  have t := sub_pos.mpr l
  linarith [mul_le_mul_of_nonneg_left (short_growth a u h) t.le,
    mul_le_mul_of_nonneg_left (dist_triangle (g z) (g 0) (g v)) t.le,
    norm_nonneg (deriv g v)]

public lemma center_eq (p : Pullback c 0 n r g) (m : v ∈ disk) :
    ‖(quad c)^[n] (g v)‖ = r*‖v‖ := by
  rw [p.solves _ m,zero_add,norm_mul,Complex.norm_real,Real.norm_of_nonneg p.pos.le]

public theorem loss (h : InfiniteReturns c) (p : Pullback c 0 n r g) (m : v ∈ disk)
    (e : g v = c) (t : ‖z‖ ≤ 1/64) :
    (r-‖critical n c‖)*dist (g z) c ≤ 3*r^2*‖(dyn c n)⁻¹‖ := by
  have j := center_eq p m
  rw [e,← critical_eq] at j
  have l : ‖deriv g v‖ = r*‖(dyn c n)⁻¹‖ := by
    have d := p.slope m
    rw [e] at d
    change ‖dyn c n‖ * ‖deriv g v‖ = r at d
    rw [norm_inv,← div_eq_mul_inv,eq_div_iff (norm_ne_zero_iff.mpr (h.nonzero _)),mul_comm,d]
  have b := one_loss p.ana p.inj t m
  rw [e,l] at b
  rw [j]
  linarith [mul_le_mul_of_nonneg_left b p.pos.le]

public lemma small_piece (p : Pullback c 0 n r g) (l : 64*R ≤ r) (k : IsPreconnected S)
    (t : MapsTo ((quad c)^[n]) S (ball 0 R)) (m : (S ∩ (g '' disk)).Nonempty) :
    S ⊆ g '' closedBall 0 (1/64) := by
  have a : closedBall (0:ℂ) (1/64) ⊆ disk := closedBall_subset_ball (by norm_num)
  have b := (isCompact_closedBall (0:ℂ) (1/64)).image_of_continuousOn
    (p.ana.continuousOn.mono a)
  have j := DiskMap.of_bij p.ana ⟨mapsTo_image _ _,p.inj,surjOn_image _ _⟩
  intro z hz
  by_contra v
  obtain ⟨_,s,⟨u,d,rfl⟩,e⟩ := k _ _ (j.openImage _ isOpen_ball Subset.rfl)
    b.isClosed.isOpen_compl (fun _ _ ↦ or_iff_not_imp_left.mpr fun j h ↦ j (image_mono a h))
    m ⟨z,hz,v⟩
  have w := mem_ball_zero_iff.mp (t s)
  rw [center_eq p d] at w
  exact e ⟨u,mem_closedBall_zero_iff.mpr
    (le_of_mul_le_mul_left (by linarith) p.pos),rfl⟩

public lemma outside_half (a : AnalyticOnNhd ℂ g disk) (u : InjOn g disk)
    (h : c ∉ g '' ball 0 (1/2)) (m : ‖z‖ ≤ 1/64) :
    4 * dist (g z) (g 0) ≤ dist (g 0) c := by
  have t : ball (0:ℂ) (1/2) ⊆ disk := ball_subset_ball (by norm_num)
  have j := not_lt.mp (fun l ↦ h (koebe_quarter' (a.mono t) (u.mono t) (mem_ball.mpr l)))
  rw [dist_comm] at j
  linarith [short_growth a u m]

end
end MandelbrotArea.Periods.Renorm.Contraction
