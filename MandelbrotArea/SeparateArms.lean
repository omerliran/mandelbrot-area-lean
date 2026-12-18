module

public import MandelbrotArea.TurningCircle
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
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Separating a finite family of arms at a point

Each arm joins the center to the outside of a disk and any two
meet only at the center. A single finite pool of points works for
every univalent self-map fixing the center and preserving avoidance
of each arm. The selected points lie in distinct complementary regions.
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Separation
noncomputable section


variable {ι : Type} {A B D S K U V : Set ℂ} {p b x y z c : ℂ}
variable {f g : ℂ → ℂ} {r R ε : ℝ} {a d e : ℂ × ℂ}


public structure Arms (Y : ι → Set ℂ) (p : ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  compact : ∀ i, IsCompact (Y i)
  conn : ∀ i, IsPreconnected (Y i)
  center : ∀ i, p ∈ Y i
  long : ∀ i, ∃ y ∈ Y i, R ≤ dist y p
  different : ∀ i j, i ≠ j → ∀ z ∈ Y i, z ∈ Y j → z = p

@[expose] public def outside (Y : ι → Set ℂ) (p : ℂ) (R : ℝ) :=
  ball p R \ ⋃ i, Y i

@[expose] public def Distinct (D : Set ℂ) (G : ι → ℂ) :=
  ∀ i j, i ≠ j → ∀ U ⊆ D, IsPreconnected U → G i ∈ U → G j ∉ U

public structure Preserves (Y : ι → Set ℂ) (p : ℂ) (R : ℝ) (g : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ g (ball p R)
  inj : InjOn g (ball p R)
  maps : MapsTo g (ball p R) (ball p R)
  center : g p = p
  avoids : ∀ i, ∀ z ∈ ball p R, g z ∈ Y i → z ∈ Y i

variable {Y : ι → Set ℂ}

public lemma Preserves.out (h : Preserves Y p R g) :
    MapsTo g (outside Y p R) (outside Y p R) := by
  rintro z ⟨m,t⟩
  refine ⟨h.maps m,fun a ↦ ?_⟩
  obtain ⟨i,y⟩ := mem_iUnion.mp a
  exact t (mem_iUnion.mpr ⟨i,h.avoids i z m y⟩)

namespace Arms
variable (s : Arms Y p R)
include s

public lemma extend (d : b ∈ sphere p R) : Bridges (fun i ↦ Y i ∪ sphere p R) p b := by
  have h : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  refine ⟨fun i ↦ (s.compact i).union (isCompact_sphere _ _),
    fun i ↦ ?_,fun i ↦ .inl (s.center i),fun _ ↦ .inr d⟩
  obtain ⟨y,m,v⟩ := s.long i
  obtain ⟨x,a,j⟩ := (s.conn i).intermediate_value (s.center i) m
    (continuous_id.dist (continuous_const (y:=p))).continuousOn
    (show R ∈ Icc (dist p p) (dist y p) from ⟨by simpa using s.pos.le,v⟩)
  exact (s.conn i).union x a (mem_sphere.mpr j) (isPreconnected_sphere h p R)

public theorem separate [Fintype ι] [Nonempty ι] (e : z ∈ outside Y p R) :
    ∃ W : Set ℂ, W.Finite ∧ W ⊆ outside Y p R ∧ ∀ g, Preserves Y p R g →
      ∃ H : ι → ℂ, (∀ i, H i ∈ W) ∧ Distinct (outside Y p R) (g ∘ H) := by
  have h : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  obtain ⟨b,d⟩ := (isConnected_sphere h p s.pos.le).nonempty
  have J := s.extend d
  let T (i) := circle p z ⁻¹' Y i
  have c (i) : IsClosed (T i) := (s.compact i).isClosed.preimage (circle_cont _ _)
  have y : z ≠ p := fun a ↦ e.2 (mem_iUnion.mpr ⟨Classical.arbitrary ι,a.symm ▸ s.center _⟩)
  have w (t) : circle p z t ∈ ball p R := by rw [mem_ball,radius]; exact e.1
  have a (i j) (k : i ≠ j) : Disjoint (T i) (T j) := by
    apply disjoint_left.mpr
    intro t m u
    have l : circle p z t = p := s.different _ _ k _ m u
    exact (dist_pos.mpr y).ne' ((radius p z t).symm.trans (dist_eq_zero.mpr l))
  have l (t) (v : circle p z t = z) : Gap T t :=
    fun i u ↦ e.2 (mem_iUnion.mpr ⟨i,v ▸ (show circle p z t ∈ Y i from u)⟩)
  obtain ⟨W,t⟩ := divide c a (l 0 (start p z)) 1
  have G := t.gaps (l 0 (start p z)) (l 1 (finish p z))
  refine ⟨circle p z '' W,t.ends.2.2.image _,?_,fun g v ↦ ?_⟩
  · rintro _ ⟨x,q,rfl⟩
    exact ⟨w x,fun A ↦ (mem_iUnion.mp A).elim fun i j ↦ G x q i j⟩
  obtain ⟨F,o,u,m,r⟩ := turn s.pos e.1 y (fun x ↦ (mem_ball.mp x).ne (mem_sphere.mp d))
    v.analytic v.inj v.maps v.center
  have D (i t) (q : (F t).1 ∈ Y i ∪ sphere p R) : t ∈ T i := by
    rw [u] at q
    exact v.avoids i _ (w t) (q.resolve_right
      (fun z ↦ (mem_ball.mp (v.maps (w t))).ne (mem_sphere.mp z)))
  obtain ⟨H,j,k⟩ := J.choose t G o m D r
  refine ⟨circle p z ∘ H,fun i ↦ mem_image_of_mem _ (j i),fun i l e A B C ↦ ?_⟩
  have U (q) : Disjoint A (Y q ∪ sphere p R) := disjoint_left.mpr fun x m n ↦
    n.elim (fun j ↦ (B m).2 (mem_iUnion.mpr ⟨q,j⟩))
      (fun j ↦ (mem_ball.mp (B m).1).ne (mem_sphere.mp j))
  have v' := k _ _ e _ C U
  rw [u,u] at v'
  exact v'

end Arms

end
end MandelbrotArea.Periods.Renorm.Separation
