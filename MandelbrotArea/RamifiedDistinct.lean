module

public import MandelbrotArea.RamifiedExact
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Two distinct centers in the case of failed coverage
-/

open Set Filter Function Metric
open scoped Topology Real
namespace MandelbrotArea.Periods.Ramified
noncomputable section

open Renorm Visits Punctures Contacts
open Contraction.Carve.Clearance
open MandelbrotArea.Schottky

variable {c a d z x y u v w : ℂ} {R r A B C K L D ε : ℝ} {q n i j b p : ℕ}
variable {f g : ℂ → ℂ} {H : ↑components}

public lemma excludes (s : InfiniteReturns c)
    {T : Set ↑components} (t : T.Finite) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {n : ℕ} {z H}, 0 < n → (quad c)^[n] z = 0 → ‖z‖ < δ →
      Stops c z n H → H ∉ T := by
  let d := infDist c Mᶜ
  have q : ∀ᶠ x in 𝓝 d, ∀ H ∈ T, x < dist c (central H).val :=
    (eventually_all_finite t).mpr fun H _ ↦ eventually_lt_nhds (beyond s.exceptional_mem.2 H)
  obtain ⟨r,p,k⟩ := Metric.mem_nhds_iff.mp q
  obtain ⟨δ,l,o⟩ := uniform_reach p
  exact ⟨δ,l,fun m e v w u ↦ (k (mem_ball.mpr
    (o s.exceptional_mem m e v)) _ u).ne w.dist_eq.symm⟩

public lemma proper (p : 0 < i) (h : i ∣ j) (u : 0 < j) (l : j < 2*i) : j = i := by
  obtain ⟨x,rfl⟩ := h
  have k : x < 2 := lt_of_mul_lt_mul_left (by rwa [mul_comm i 2]) p.le
  have d : x ≠ 0 := by intro e; simp [e] at u
  rw [show x = 1 by omega,mul_one]

public lemma uniqueness (p : n < 2*period H)
    (u : ∀ G : ↑components, period G ≤ n → (central G).val ∈ ball c R → G = H)
    (v : a ∈ ball c R) (l : i < n) (t : critical i a = 0) :
    a = (central H).val ∧ i+1 = period H := by
  obtain ⟨G,w,b⟩ := LocalSize.hit t
  have g := Nat.le_of_dvd (Nat.succ_pos _) b
  have m := u G (by omega) (by rwa [w])
  subst G
  exact ⟨w.symm,proper (period_pos _) b (Nat.succ_pos _) (by omega)⟩

public theorem distinct (s : InfiniteReturns c) (t : Stops c z n H)
    (g : Compete c n (66*reach c z n)) (j : Double.cost^2 < score c H) :
    ∃ G : ↑components, G ≠ H ∧ period G ≤ n ∧ (central G).val ∈ ball c (66*reach c z n) := by
  have w : 0 < reach c z n := by rw [← t.dist_eq]; exact center_dist_pos s.exceptional_mem.2 _
  have k : dist (central H).val c = reach c z n := (dist_comm _ _).trans t.dist_eq
  by_contra! d
  have y (G : ↑components) (a : period G ≤ n) (m : (central G).val ∈ ball c (66*reach c z n)) :
      G = H := Classical.byContradiction fun v ↦ d G v a m
  rcases lt_or_ge n (2 * period H) with l|l
  · obtain ⟨x,y',i,j,o,r,a,b,v,h,e⟩ := g
    obtain ⟨u₁,u₂⟩ := uniqueness l y o a v
    obtain ⟨v₁,v₂⟩ := uniqueness l y r b h
    exact e.elim (fun e ↦ e (u₁.trans v₁.symm)) (fun e ↦ e (by omega))
  have b : Double.Spaced H (reach c z n) := by
    intro G v
    by_contra! a
    have m : (central G).val ∈ ball c (66*reach c z n) := mem_ball.mpr
      ((dist_triangle _ (central H).val _).trans_lt (by linarith only [w,a,k]))
    have h := period_pos H
    have l' : period G ≤ n := by rcases v with e|e <;> omega
    have e := congrArg period (y G l' m)
    rcases v with r|r <;> omega
  have e := b.bound w
  rw [← t.dist_eq] at e
  exact j.not_ge (pow_le_pow_left₀ (mul_nonneg dist_nonneg (jac_pos _).le) e 2)

end
end MandelbrotArea.Periods.Ramified
