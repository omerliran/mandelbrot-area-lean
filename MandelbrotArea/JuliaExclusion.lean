module

public import MandelbrotArea.JuliaRecords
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
# Stable exclusion from long levels

Locally consistent choices of exit times propagate along the
connected filled set of a level. The resulting relation excludes
an open neighborhood of each nonzero point of the base filled
set for all sufficiently long levels at nearby parameters.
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

public theorem Windows.connect (W : Windows c c' z p i n G H R a b)
    (h : Recurrence.Nonrecurrent c)
    (D : Level c' q U V) (l : i ≤ q) (v : 0 < n)
    (m : x ∈ filled ((quad c')^[q]) U) (t : y ∈ filled ((quad c')^[q]) U)
    (d : eligible c' z p i n a b x j) (s : eligible c' z p i n a b y k) :
    Link c {z}ᶜ (project c c' i n G H x j) (project c c' i n G H y k) := by
  let E := eligible c' z p i n a b
  let P := project c c' i n G H
  let L (x y : ℂ) := ∀ j k, E x j → E y k → Link c {z}ᶜ (P x j) (P y k)
  suffices L x y from this j k d s
  apply D.connected.2.induction₂ L _ _ _ m t
  · intro x a
    obtain ⟨j,d⟩ := W.exists_eligible D l v a
    have b := level_bound D a
    filter_upwards [self_mem_nhdsWithin,
      d.open.filter_mono nhdsWithin_le_nhds,(W.stable h b d).filter_mono nhdsWithin_le_nhds]
      with y f r m i k u w
    exact ((W.agree h b u d).trans m).trans (W.agree h (level_bound D f) r w)
  · intro x y z _ d _ f g j k u w
    obtain ⟨m,r⟩ := W.exists_eligible D l v d
    exact (f j m u r).trans (g m k r w)
  · exact fun _ _ _ _ a i j v u ↦ (a j i u v).symm

public theorem Windows.exclude (W : Windows c c' z p i n G H R a b)
    (h : Recurrence.Nonrecurrent c) (v : 0 < n)
    (o : a < dist 0 z) (r : a < dist x z)
    (m : Link c {z}ᶜ (retract c x) y) (t : z ∈ arc c 0 y)
    (D : Level c' q U V) (l : i ≤ q) :
    x ∉ filled ((quad c')^[q]) U := by
  intro g
  have d : Link c {z}ᶜ (retract c 0) (retract c x) :=
    W.connect h D l v D.critical g (j:=0) (k:=0) o r
  rw [retract_self (origin h.mem)] at d
  have u := ((d.trans m).label h).mpr t
  have k : z = 0 := (Piece.single (origin h.mem)).span rfl rfl u
  rw [k,dist_self] at o
  exact o.not_ge W.outer_pos.le

public theorem exclude (h : Recurrence.Nonrecurrent c)
    (m : x ∈ body c) (d : x ≠ 0) :
    ∃ O ∈ 𝓝 x, ∃ N, ∀ᶠ a in 𝓝 c, ∀ q ≥ N, ∀ U V, Level a q U V →
      ∀ y ∈ O, y ∉ filled ((quad a)^[q]) U := by
  have k := span_piece h (origin h.mem) m
  obtain ⟨S,l,t,g,f⟩ := k.except_one ⟨x,right _ _ _,0,left _ _ _,d⟩ h x
  obtain ⟨z,b,u⟩ := marks l t h
  have v : x ≠ z := fun a ↦ f (a.symm ▸ b)
  have j : (0:ℂ) ≠ z := (show z ≠ 0 from u.1.safe 0).symm
  obtain ⟨p,i,n,A⟩ := u.data h
  obtain ⟨G,H,R,a,w,q,y⟩ := A.windows h (lt_min (dist_pos.mpr j) (dist_pos.mpr v))
  have c₁ : a < dist 0 z := by linarith [(lt_min_iff.mp q).1,dist_pos.mpr j]
  have c₂ : a < dist x z := by linarith [(lt_min_iff.mp q).2,dist_pos.mpr v]
  have L := link_near h m (isClosed_singleton.isOpen_compl.mem_nhds v)
  have T := (h.shrinking.retract_cont).tendsto x
  rw [retract_self m] at T
  let O := {y | a < dist y z ∧ Link c {z}ᶜ (retract c y) x}
  have o : O ∈ 𝓝 x := by
    filter_upwards [((continuous_id.dist (continuous_const (y:=z))).tendsto x).eventually_const_lt c₂,
      T.eventually L] with y r s using ⟨r,(s (h.shrinking.retract_mem _)).symm⟩
  refine ⟨O,o,i,?_⟩
  filter_upwards [y] with a W q r U V D y hy using
    W.exclude h A.pos c₁ hy.1 hy.2 (g b) D r

end
end MandelbrotArea.Periods.Renorm.Julia
