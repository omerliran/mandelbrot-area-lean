module

public import MandelbrotArea.RamifiedDichotomy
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
# The period of the obstruction records the first change of radius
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

/-- Continuation radius after dropping j initial steps. We only use j<n. -/
@[expose] public def radius (c z : ℂ) (n j : ℕ) :=
  reach c ((quad c)^[j] z) (n-j)

@[simp] public lemma radius_zero (c z : ℂ) (n : ℕ) :
    radius c z n 0 = reach c z n := by simp [radius]

public lemma remains (e : (quad c)^[n] z = 0) (h : j ≤ n) :
    (quad c)^[n-j] ((quad c)^[j] z) = 0 := by
  rwa [← iterate_add_apply,Nat.sub_add_cancel h]

public lemma monotone_radius (e : (quad c)^[n] z = 0) (a : c ∉ attracting)
    (v : i ≤ j) (h : j < n) : radius c z n i ≤ radius c z n j := by
  apply csSup_le
  · exact ⟨_,regular_inside a (by omega : 0 < n-i) (remains e (by omega))⟩
  rintro R ⟨g,p,u⟩
  apply le_csSup (bounded _ _ (by omega : 0 < n-j))
  have k := Rigidity.marks p (by omega : j-i ≤ n-i)
  rw [show n-i-(j-i) = n-j by omega] at k
  refine ⟨_,k,?_⟩
  change (quad c)^[j-i] (g c) = _
  rw [u,← iterate_add_apply,Nat.sub_add_cancel v]

public theorem Stops.inherit (h : Stops c z n H) (s : InfiniteReturns c)
    (e : (quad c)^[n] z = 0) (v : j + period H ≤ n) :
    Stops c ((quad c)^[j] z) (n-j) H := by
  obtain ⟨r,m,q,g,y,d,i,o,u,b,k⟩ := h.data
  have l : j < n := by omega
  have a := monotone_radius e s.exceptional_mem.2 (Nat.zero_le _) l
  rw [radius_zero] at a
  have j' : g c = (quad c)^[m-j] ((quad c)^[j] z) := by
    rw [← iterate_add_apply,Nat.sub_add_cancel (by omega),b]
  have p : 0 < n-j := by omega
  have t : radius c z n j = reach c z n := by
    refine le_antisymm (le_of_not_gt ?_) a
    intro w
    obtain ⟨R,x,z₀⟩ := exists_between (lt_min y w)
    obtain ⟨z₁,z₂⟩ := lt_min_iff.mp z₀
    have m₀ : Route.Collision c ((quad c)^[j] z) (n-j) R :=
      ⟨m-j,q,g,(central H).val,by omega,by omega,Route.restrict u (ball_subset_ball z₁.le),
        j',mem_ball.mpr (by rwa [dist_comm,h.dist_eq]),k⟩
    obtain ⟨F,F₀,F₁⟩ := regular_of_lt s p (remains e l.le) z₂
    exact m₀.blocks ((positive s (by omega : 0 < n) e).trans x) F₀ F₁
  exact ⟨h.dist_eq.trans t.symm,r,m-j,q,g,t.trans_lt y,by omega,by omega,o,u,j',k⟩

public lemma Stops.jump (h : Stops c z n H) (w : 1 < period H) :
    reach c z n < radius c z n (n-period H+1) := by
  obtain ⟨r,m,q,g,y,d,i,o,u,b,_⟩ := h.data
  rw [radius,show n-period H+1=m by omega,show n-m=q by omega]
  exact y.trans_le (le_csSup (bounded c _ (by omega : 0 < q)) ⟨g,u,b⟩)

public theorem unique_period (s : InfiniteReturns c) (e : (quad c)^[n] z = 0)
    {G : ↑components} (h : Stops c z n H) (k : Stops c z n G) : period H = period G := by
  have aux {G H : ↑components} (h : Stops c z n H) (k : Stops c z n G) :
      period H ≤ period G := by
    by_contra! l
    have i := h.le
    have m := k.inherit s e (by omega : n-period H+1+period G ≤ n)
    have r := h.jump (lt_of_le_of_lt (period_pos G) l)
    exact r.ne (k.dist_eq.symm.trans m.dist_eq)
  exact le_antisymm (aux h k) (aux k h)

public lemma Stops.full (h : Stops c z n H) (s : InfiniteReturns c)
    (e : (quad c)^[n] z = 0) (l : reach c z n < radius c z n 1) : period H = n := by
  refine le_antisymm h.le (le_of_not_gt ?_)
  intro t
  have m := h.inherit s e (by omega : 1 + period H ≤ n)
  exact l.ne (h.dist_eq.symm.trans m.dist_eq)

public lemma Stops.longer (h : Stops c z (q+1) H) (s : InfiniteReturns c)
    (e : (quad c)^[q+1] z = 0) (p : 0 < q)
    (d : reach c z (q+1) < R) (v : R < radius c z (q+1) 1) :
    ∃ f, Pull c R q f ∧ f c = quad c z ∧ f (central H) = (central H).val := by
  have x := h.full s e (d.trans v)
  obtain ⟨r,m,i,g,l,j,b,o,u,t,k⟩ := h.data
  rw [show m=1 by omega,iterate_one] at t
  have i₀ : i = q := by omega
  subst i
  rw [radius,Nat.add_sub_cancel,iterate_one] at v
  obtain ⟨f,y,w⟩ := regular_of_lt s p (by rwa [iterate_succ_apply] at e) v
  have a := positive s (Nat.succ_pos _) e
  let V := ball c r ∩ ball c R
  have v₀ : c ∈ V := ⟨mem_ball_self (a.trans l),mem_ball_self (a.trans d)⟩
  have v₁ : (central H).val ∈ V := by
    constructor <;> rw [mem_ball,dist_comm,h.dist_eq] <;> assumption
  have r₀ : V ⊆ ball c r := inter_subset_left
  refine ⟨f,y,w,Eq.trans ?_ k⟩
  exact Route.identify (β := id) ((convex_ball c r).inter (convex_ball c R)).isPreconnected
    continuousOn_id (u.ana.continuousOn.mono r₀) (fun _ a ↦ a.2) y (fun _ z ↦ u.ends _ z.1)
    v₀ (w.trans t.symm) _ v₁

end
end MandelbrotArea.Periods.Ramified
