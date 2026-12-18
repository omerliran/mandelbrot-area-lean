module

public import MandelbrotArea.UnivalentStep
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
# From critical disks to arbitrary target disks

Control of all pullbacks over the critical disk gives a comparison
of distances to the critical value with a fixed additive term.
On univalent pieces, comparison to a nearby escaping point gives
the same estimate.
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

@[expose] public def drift (c : ℂ) (τ R : ℝ) (x : ℂ) := dist x c + τ*R^2

public lemma value_boundary (h : InfiniteReturns c) : c ∈ frontier (body c) := by
  have j := h.exceptional_mem.1
  have e : quad c 0 = c := by simp [quad]
  refine ⟨subset_closure ((Recurrence.region j).orbit 0),fun t ↦ (on_julia h).2 ?_⟩
  have o : Continuous (quad c) := (entire c 1).continuous
  have k := o.continuousAt (x:=0)
  rw [ContinuousAt,e] at k
  refine mem_interior_iff_mem_nhds.mpr (mem_of_superset
    (k (mem_interior_iff_mem_nhds.mp t)) ?_)
  intro z a
  change quad c z ∈ body c at a
  have l := (body_iff j).mp (show point c z 1 ∈ body c from a)
  rw [value_iter] at l
  exact (body_iff j).mpr ((value_le c z).eq_or_lt.resolve_right fun r ↦
    (pow_lt_one₀ (value_pos c z).le r (by decide : (2:ℕ)^1 ≠ 0)).ne l)

public structure Gate (c : ℂ) (τ δ R : ℝ) (U : Set ℂ) : Prop where
  control : Small c τ δ
  pos : 0 < R
  le : R ≤ δ
  count : ∃ I, Net I ∧ 10^(I.card)*τ ≤ 1
  space : IsOpen U
  around : body c ⊆ U
  marker : ∃ b ∈ ball c (τ*R^2), ∀ n, (quad c)^[n] b ∉ U

public theorem gate (h : Small c τ δ) (p : 0 < R) (l : R ≤ δ)
    (m : ∃ I, Net I ∧ 10^(I.card)*τ ≤ 1) : ∃ U, Gate c τ δ R U := by
  have j := h.returns
  obtain ⟨b,t,e⟩ := escape_near (value_boundary j) (mul_pos h.tau (sq_pos_of_pos p))
  obtain ⟨U,o,s,a⟩ := shelter j.exceptional_mem.1 e
  exact ⟨U,h,p,l,m,o,s,b,t,a⟩

@[expose] public def Route (c y : ℂ) (R r : ℝ) (n : ℕ) (S : Set ℂ) :=
  Lift c y n r S ∨ ∃ j k, n = k + (j+1) ∧ MapsTo ((quad c)^[j]) S (ball 0 R) ∧
    Lift c y k r ((quad c)^[j+1] '' S)

@[expose] public def Paths (c : ℂ) (R : ℝ) (U : Set ℂ) (n : ℕ) :=
  ∀ y r, Guard U y r → ∀ S, IsPreconnected S →
    MapsTo ((quad c)^[n]) S (ball y r) → Route c y R r n S

namespace Gate
variable (s : Gate c τ δ R U)
include s

public lemma compare (h : Guard U y r) (d : Route c y R r n S)
    (t : IsPreconnected S) (v : MapsTo ((quad c)^[n]) S (ball y (r/4096)))
    (m : x ∈ S) (u : z ∈ S) : drift c τ R x ≤ 9*drift c τ R z := by
  have a := mul_pos s.control.tau (sq_pos_of_pos s.pos)
  unfold drift
  rcases d with ⟨g,p,k⟩|⟨j,_,_,l,_⟩
  · obtain ⟨b,q,f⟩ := s.marker
    have e : b ∉ g '' disk := fun y ↦ f n (inside h (plain p) y)
    have b' := mem_ball.mp q
    have V (x) (j : x ∈ S) : 2*dist x (g 0) ≤ dist (g 0) b := by
      obtain ⟨w,hw,rfl⟩ := k j
      have l := to_target p.pos (show y + (r:ℂ)*w ∈ ball y (r/4096) from
        by rw [← p.solves _ hw]; exact v j)
      exact relative p.ana p.inj Charts.center_mem hw
        (by simp only [mobius_def,map_zero,zero_mul,sub_zero,zero_sub,div_one,norm_neg]; linarith) e
    linarith [V _ m,V _ u,dist_triangle x (g 0) c,dist_triangle (g 0) z c,
      dist_comm (g 0) z,dist_triangle (g 0) c b,dist_comm c b,dist_nonneg (x:=z) (y:=c)]
  linarith [s.control.compare s.pos s.le t l m u,dist_nonneg (x:=z) (y:=c)]

end Gate

end
end MandelbrotArea.Periods.Renorm.Contraction
