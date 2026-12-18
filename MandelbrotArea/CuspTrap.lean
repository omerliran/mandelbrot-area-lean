module

public import MandelbrotArea.CuspDescent
public import MandelbrotArea.RimFormer
public import MandelbrotArea.TrapChart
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
import Ray.Analytic.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# An encounter far from the rim forces a strict trapping disk
-/

open Set Filter Function Metric
open scoped Topology Real

namespace MandelbrotArea.Periods.Renorm.Contraction.Carve
noncomputable section


variable {c x z y v : ℂ} {g : ℂ → ℂ} {n q i j : ℕ} {R r B δ : ℝ} {P : Set ℂ}
variable {d : ℕ} {f : ℂ → ℂ} {S : Set ℂ}

variable {t u w a b : ℂ} {m k l : ℕ} {ε η : ℝ} {U V K A T D : Set ℂ}

open Expansion Julia Envelope
open scoped ComplexConjugate

variable {D₀ L H τ A₀ ρ σ d₀ : ℝ} {I : Finset ℕ}
open Recurrence

open Univalent.Cut
variable {C : ℝ} {φ ψ : ℂ → ℂ}

variable {α β κ σ : ℝ}
open Rigidity

open Visits.Punctures.Preimages Univalent.Punctured
namespace Clearance

open Visits

@[expose] public def Hole (c : ℂ) (n : ℕ) (ρ : ℝ) :=
  ∀ y, Earlier c n y → ρ ≤ dist y c

public structure Scale (c : ℂ) (n : ℕ) (R ρ ε : ℝ) : Prop where
  pos : 0 < R
  rad : 0 < ρ
  small : ε ≤ 1/2
  bound : 10^120 * R^2 ≤ ε * ρ
  hole : Hole c n ρ

namespace Scale

variable (s : Scale c n R ρ ε)
include s

public lemma large : 10^120 * R^2 ≤ ρ := by
  linarith only [s.rad,s.bound,mul_le_mul_of_nonneg_right s.small s.rad.le]

public lemma spacing : Spacing c R n := fun y m ↦
  (show (1024*R)^2 ≤ ρ by linarith only [s.large,sq_nonneg R]).trans (s.hole y m)

public lemma inward : (1024 * R)^2 < ρ/10^103 := by
  linarith only [s.large,s.rad]

end Scale

/-- A disk about the critical value parametrized away from the rim of the chart. -/
public structure Trap (c : ℂ) (i : ℕ) (R ρ : ℝ) (f g : ℂ → ℂ) : Prop where
  chart : Chart c R i f g
  covers : ∀ z ∈ ball c (ρ/10^103), ∃ w ∈ disk,
    g w = z ∧ 1/(2*10^50) ≤ 1-‖w‖

@[expose] public def ClearValue (c : ℂ) (i : ℕ) (x : ℂ) (ρ : ℝ) :=
  ∀ j ≤ i, ρ ≤ dist ((quad c)^[j] x) c

public lemma Hole.values (s : Hole c n ρ) (l : i < n) (e : (quad c)^[i] x = 0) :
    ClearValue c i x ρ := by
  intro j b
  refine s _ ⟨i-j,by omega,?_⟩
  rw [← iterate_add_apply,Nat.sub_add_cancel b,e]

public theorem caught_at (h : Chart c R i f g) (m : v ∈ disk) (e : g v = c)
    (b : (1/10^25)^2 < 1-‖v‖) (k : ρ ≤ dist (g 0) c) :
    Trap c i R ρ f g := by
  have t := (Univalent.reverse_growth h.source.ana h.source.inj (mem_ball_zero_iff.mp m)).1
  rw [e,← dist_eq_norm] at t
  let r := (1-‖v‖)/2
  have s : ball v r ⊆ disk :=
    ball_subset_ball' (by rw [dist_zero_right]; unfold r; linarith only [b])
  have u : ρ/10^103 ≤ r * ‖deriv g v‖/4 := by
    have d := mul_le_mul_of_nonneg_right b.le (dist_nonneg (x:=g 0) (y:=c))
    have z := mul_le_mul_of_nonneg_right b.le (norm_nonneg (deriv g v))
    unfold r
    linarith only [k,t,d,z,norm_nonneg (deriv g v)]
  refine ⟨h,fun z p ↦ ?_⟩
  obtain ⟨w,w',rfl⟩ := koebe_quarter' (h.source.ana.mono s) (h.source.inj.mono s)
    (show z ∈ ball (g v) _ by rw [e]; exact ball_subset_ball u p)
  refine ⟨w,s w',rfl,?_⟩
  have q := mem_ball.mp w'
  rw [dist_eq_norm] at q
  unfold r at q
  linarith only [q,b,norm_sub_norm_le w v]

public theorem caught (h : Chart c R i f g) (m : v ∈ disk) (e : g v = c)
    (b : (1/10^25)^2 < 1-‖v‖) (l : i < n) (a : Hole c n ρ) :
    Trap c i R ρ f g :=
  caught_at h m e b (a (g 0) ⟨i,l,(h.solves _ Charts.center_mem).trans h.base⟩)

public lemma Trap.into (h : Trap c i R ρ f g) :
    MapsTo ((quad c)^[i+1]) (ball c (ρ/10^103)) (closedBall c ((1024*R)^2)) := by
  intro z m
  obtain ⟨w,u,rfl,_⟩ := h.covers _ m
  rw [mem_closedBall,iterate_succ_apply',h.chart.solves _ u,dist_eq_norm,quad,
    add_sub_cancel_right,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (h.chart.bound u)).le _

public theorem Scale.shallow (s : Scale c n R ρ ε) (u : NoShort c n) : Shallow c R n := by
  intro i l f g v h m e
  by_contra! b
  have p := s.pos
  exact u _ l (disk_attracts (by positivity) s.inward (caught h m e b l s.hole).into)

public theorem Scale.clearance (s : Scale c n R ρ ε) (u : NoShort c n) :
    ∀ i < n, R ≤ ‖critical i c‖ :=
  fun _ l ↦ avoids_zero s.pos s.spacing (s.shallow u) l

end Clearance

end
end MandelbrotArea.Periods.Renorm.Contraction.Carve
