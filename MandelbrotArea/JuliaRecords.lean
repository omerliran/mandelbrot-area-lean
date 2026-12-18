module

public import MandelbrotArea.JuliaExit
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Exit times and projections back to the base dynamical plane

Index zero uses the ordinary retraction. Index j+1 uses j
iterations at the periodic point and the two inverse charts.
An overlap is intentional, so each eligible index persists on
an open neighborhood.
-/

open Set Filter Function Metric MeasureTheory
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Julia
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}
variable {ε a b t s u : ℝ} {w : ℂ} {K U V : Set ℂ}

open Expansion Tip
variable {p a₀ c' : ℂ} {m : ℕ} {L : ℝ} {G H : ℂ → ℂ}
variable {k : ℕ}

@[expose] public def eligible (c z p : ℂ) (i n : ℕ) (a b : ℝ) (x : ℂ) : ℕ → Prop
  | 0 => a < dist x z
  | j+1 => dist x z < 2*a ∧ Seen c p b n (point c x i) j

@[expose] public def project (c c' : ℂ) (i n : ℕ) (G H : ℂ → ℂ) (x : ℂ) : ℕ → ℂ
  | 0 => retract c x
  | j+1 => H (G^[j] (retract c (point c' (point c' x i) (n*j))))

public lemma eligible.open (t : eligible c z p i n a b x j) :
    ∀ᶠ y in 𝓝 x, eligible c z p i n a b y j := by
  have k := (continuous_id.dist (continuous_const (y:=z))).tendsto x
  cases j with
  | zero => exact k.eventually_const_lt t
  | succ j =>
    rw [eligible] at t
    exact (k.eventually_lt_const t.1).and (((cont_point c i).tendsto x).eventually t.2.eventual)

namespace Windows
variable (W : Windows c c' z p i n G H R a b)
include W

public lemma exists_eligible (h : Level c' q U V) (l : i ≤ q) (v : 0 < n)
    (t : x ∈ filled ((quad c')^[q]) U) :
    ∃ j, eligible c' z p i n a b x j := by
  rcases lt_or_ge a (dist x z) with r|r
  · exact ⟨0,r⟩
  have u : dist x z < 2*a := by linarith [W.outer_pos]
  obtain ⟨j,d⟩ := W.seen h l v t u
  exact ⟨j+1,u,d⟩

public lemma exit_point (m : x ∈ body c') (t : eligible c' z p i n a b x (j+1)) :
    retract c (point c' (point c' x i) (n*j)) ∈ punct p R := by
  rw [eligible] at t
  refine W.exit _ (forward (forward m _) _) ⟨t.2.2.le,?_⟩
  cases j with
  | zero =>
    rw [mul_zero]
    exact (W.enter x (mem_closedBall.mpr t.1.le)).1.le
  | succ j =>
    rw [later_step]
    exact (W.step _ (mem_closedBall.mpr (t.2.1 j j.lt_succ_self).le)).le

public lemma agree_next (m : x ∈ body c') (t : eligible c' z p i n a b x (j+1))
    (l : j < k) (u : eligible c' z p i n a b x (k+1)) :
    Link c {z}ᶜ (project c c' i n G H x (j+1)) (project c c' i n G H x (k+1)) := by
  rw [eligible] at t u
  obtain ⟨g,v⟩ := W.adjacent _ (forward (forward m i) (n*j))
    ⟨t.2.2.le,(u.2.1 _ l).le⟩
  have d : k = j+1 := by
    by_contra e
    have r := u.2.1 (j+1) (by omega)
    rw [later_step] at r
    exact g.not_ge r.le
  subst k
  rw [project,project,later_step,iterate_succ_apply G]
  exact W.base.link j v

public lemma agree_outer (m : x ∈ body c') (t : eligible c' z p i n a b x 0)
    (u : eligible c' z p i n a b x (j+1)) :
    Link c {z}ᶜ (project c c' i n G H x 0) (project c c' i n G H x (j+1)) := by
  change a < dist x z at t
  rw [eligible] at u
  obtain ⟨g,v⟩ := W.overlap _ m ⟨t.le,u.1.le⟩
  cases j with
  | zero => simpa [project,point] using v
  | succ j =>
    have r := u.2.1 0 (by omega)
    rw [mul_zero] at r
    exact (g.not_ge (show dist (point c' x i) p ≤ 2*b from r.le)).elim

public lemma stable (h : Recurrence.Nonrecurrent c)
    (m : x ∈ body c') (t : eligible c' z p i n a b x j) :
    ∀ᶠ y in 𝓝 x,
      Link c {z}ᶜ (project c c' i n G H x j) (project c c' i n G H y j) := by
  cases j with
  | zero =>
    have r := link_near h (h.shrinking.retract_mem x)
      (isClosed_singleton.isOpen_compl.mem_nhds (W.away x m (le_of_lt t)))
    filter_upwards [((h.shrinking.retract_cont).tendsto x).eventually r]
      with y d using d (h.shrinking.retract_mem _)
  | succ j =>
    have r := link_near h (h.shrinking.retract_mem _)
      ((punct_open p R).mem_nhds (W.exit_point m t))
    have v := (h.shrinking.retract_cont).comp ((cont_point c' (n*j)).comp (cont_point c' i))
    filter_upwards [(v.tendsto x).eventually r] with y d
    exact W.base.link j (d (h.shrinking.retract_mem _))

public lemma agree (h : Recurrence.Nonrecurrent c)
    (m : x ∈ body c') (t : eligible c' z p i n a b x j) (u : eligible c' z p i n a b x k) :
    Link c {z}ᶜ (project c c' i n G H x j) (project c c' i n G H x k) := by
  have r (j k) (l : j < k) (v : eligible c' z p i n a b x j)
      (w : eligible c' z p i n a b x k) :
      Link c {z}ᶜ (project c c' i n G H x j) (project c c' i n G H x k) := by
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => exact W.agree_outer m v w
      | succ j => exact W.agree_next m v (Nat.lt_of_succ_lt_succ l) w
  rcases lt_trichotomy j k with l|l|l
  · exact r _ _ l t u
  · subst k
    exact (W.stable h m t).self_of_nhds
  · exact (r _ _ l u t).symm

end Windows

end
end MandelbrotArea.Periods.Renorm.Julia
