module

public import MandelbrotArea.SquareCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The auxiliary errors determine all auxiliary registers
-/

open Set Filter Function
open scoped Topology Real

namespace MandelbrotArea.Factors.Separated
noncomputable section

variable {α : Type} [Fintype α] {u v : Input α}

public theorem unique (b : raw u = raw v) (e : err u = err v) : u = v := by
  have a : H u = H v := by
    have h := congrFun e .origin
    rw [err,err,b] at h
    omega
  have g (i : α) : A u i = A v i := by
    have h := congrFun e (.single i)
    rw [err,err,a,b] at h
    omega
  have f (i j : α) : B u i j = B v i j := by
    have h := congrFun e (.pair i j)
    rw [err,err,a,g,g] at h
    omega
  have l (i j : α) : u (.inr (.lower i j)) = v (.inr (.lower i j)) := by
    have h := congrFun e (.lower i j)
    rw [err,err,polarized,polarized,a,g,g,f] at h
    omega
  funext i
  rcases i with i|t
  · exact congrFun b i
  cases t with
  | origin => exact a
  | single i => exact g i
  | positive i =>
    have h := congrFun e (.positive i)
    rw [err,err,a,g] at h
    omega
  | pair i j => exact f i j
  | lower i j => exact l i j
  | upper i j =>
    have h := congrFun e (.upper i j)
    rw [err,err,a,l] at h
    omega

public theorem embed_of_zero (h : ∀ i, err u i = 0) : embed (raw u) = u :=
  unique rfl ((embed_err _).trans (funext h).symm)

public theorem raw_inj : Injective (fun u : Input α ↦ (raw u,err u)) :=
  fun _ _ h ↦ unique (congrArg Prod.fst h) (congrArg Prod.snd h)

public theorem good_inj : Injective (fun u : {u : Input α // Good u} ↦ (X u.1,err u.1)) := by
  rintro ⟨u,p⟩ ⟨v,q⟩ h
  obtain ⟨b,e⟩ := Prod.mk.inj h
  change err u = err v at e
  change X u = X v at b
  apply Subtype.ext
  change u = v
  refine unique ?_ e
  funext i
  have y := congrFun e (.single i)
  rw [err,err,p.one,q.one,b] at y
  omega

end
end MandelbrotArea.Factors.Separated
