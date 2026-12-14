module

public import P.M61352

@[expose] public section

noncomputable section
namespace w357961.w560388.w779380
open w357961.w080701
variable {K : Type} [Field K] {M : w322504.{0} K}

section Over
variable {Z Z' : Type} {L : Z → w816164 M} {L' : Z' → w816164 M} {φ φ' : v879065 M}

def Over (L : Z → w816164 M) (φ : v879065 M) : Prop := ∀ ψ, (∀ z, (L z).w697109 ψ) → Commute ψ φ

theorem Over.v688623 (z : Z) (f : ℝ → K) : Over L ((L z).v688623 f) := fun _ hψ => (hψ z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ =>
  (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.v308409 {u : (v879065 M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ =>
  (h ψ hψ).units_inv_right
theorem Over.v796371 (keep : ∀ z z', (L z).w746031 (L' z').up ∧ (L z).w746031 (L' z').w807418)
    (h : Over L φ) (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => w816164.w961386 (keep z z').1 (keep z z').2 f
end Over

section w696799
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → w816164 M} {c c' : ℝ}

theorem _root_.w357961.w560388.w891323.over (u : w891323 L D c) (ξ : WittVector p K) :
    Over L (u.U ξ).1 := fun ψ hψ => (u.w067924 ψ hψ).1 ξ
theorem _root_.w357961.w560388.w891323.w809559 (u : w891323 L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).w911999 T) : Stab (u.U ξ).1 T := ((u.w006465 T h).1 ξ).1
theorem _root_.w357961.w560388.w891323.w881769 (u : w891323 L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).w911999 T) : Stab (u.U ξ)⁻¹.1 T := ((u.w006465 T h).1 ξ).2
def _root_.w357961.w560388.w891323.mono (u : w891323 L D c) (h : c ≤ c') : w891323 L D c' :=
  { u with
    w692588 := fun ξ ε => (u.w692588 ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end w696799

theorem w839227 {φ e : v879065 M} (he : e * e = e) (h : Stab φ (v825352 e))
    (h' : Stab φ (v825352 (1 - e))) :
    Commute φ e := by
  have w681963 : (1 - e) * (1 - e) = 1 - e := by noncomm_ring; rw [he]; abel
  have h1 := (w210015 he).1 ((w613999 φ e).trans_le h)
  have h2 := (w210015 w681963).1 ((w613999 φ _).trans_le h')
  have key : e * φ - e * (φ * e) = 0 := by
    rw [← neg_eq_zero, ← sub_eq_zero.2 h2]; noncomm_ring
  exact ((sub_eq_zero.1 key).trans h1).symm
section Prod
variable {σ : Type}

theorem w624607 {A : Type} [Monoid A] {f g : σ → A}
    (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) :
    (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    have hc : Commute (g b) (l.map f).prod :=
      Commute.list_prod_right _ _ (List.forall_mem_map.2 fun β hβ => h b β fun e => hb (e ▸ hβ))
    simp only [List.map_cons, List.prod_cons, ih hl, mul_assoc, hc.left_comm]
theorem w742442 {f : σ → v879065 M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact Stab.v122109 S
  | cons b l ih => simpa only [List.map_cons, List.prod_cons] using (h b).mul ih
theorem w940374 {f : σ → v879065 M} {x : M.F} {c : ℝ} (h : ∀ β, w633124 (f β) x x c)
    (l : List σ) :
    w633124 (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using w633124.w480367 fun a => Stab.v122109 (x.step a)
  | cons b l ih =>
    simpa [add_mul, add_comm] using (h b).mul ih
variable [Fintype σ]

def w836132 {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem w242503 {A : Type} [Monoid A] : w836132 (fun _ : σ => (1 : A)) = 1 := by
  simp [w836132]
variable {Z : σ → Type} {L : ∀ β, Z β → w816164 M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).w746031 (L β' z').up ∧ (L β z).w746031 (L β' z').w807418)
include keep

theorem w016867 {f g : σ → v879065 M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    w836132 f * w836132 g = w836132 fun β => f β * g β :=
  (w624607 (fun β β' w713276 => Over.v796371 (keep β β' w713276) (hg β) (hf β'))
    (Finset.nodup_toList _)).symm
def w763363 (u : σ → (v879065 M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (v879065 M)ˣ where
  val := w836132 fun β => (u β).1
  inv := w836132 fun β => (u β)⁻¹.1
  val_inv := by simp only [w016867 keep hu fun β => (hu β).v308409, Units.mul_inv, w242503]
  inv_val := by simp only [w016867 keep (fun β => (hu β).v308409) hu, Units.inv_mul, w242503]
end Prod

end w357961.w560388.w779380
