import P.M11758

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 Encodable w525255

namespace w955207

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem w799422 (x y : ℕ → ℂ) : w392675 x y 0 = x 0 := w610320 x y 0

theorem w670021 (x y : ℕ → ℂ) : w392675 x y 3 = y 1 := w329752 x y 1

theorem w812013 : encode true = 1 := rfl

theorem w138483 : encode false = 0 := rfl

theorem w890333 (n : ℕ) : encode n = n := rfl

theorem w087431 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (h : ∀ a x, φ a x = ψ a x) : v425721 ψ :=
  w650567 hφ fun a x => by rw [h]

theorem w367020 {A B : ℂ} {G : ℂ → ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [true, false], y (encode b) = bif b then A else B) ∧ G (y 1) (y 0)) ↔ G A B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have h1 : y 1 = A := hy true (by simp)
    have h0 : y 0 = B := hy false (by simp)
    rwa [h1, h0] at hg
  · intro h
    refine ⟨fun k => if k = 1 then A else B, fun b _ => ?_, by simpa using h⟩
    cases b <;> rfl

theorem w992329 {A : ℂ} {G : ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [()], y (encode b) = A) ∧ G (y 0)) ↔ G A :=
  ⟨fun ⟨y, hy, hg⟩ => by rwa [show y 0 = A from hy () (List.mem_singleton_self _)] at hg,
    fun h => ⟨fun _ => A, fun _ _ => rfl, h⟩⟩

variable (D : w717639)
include D

theorem w481012 {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} {v : α × ℕ → ℕ} (hφ : v425721 φ) (hf : Computable f)
    (w573381 : Computable v) : v425721 fun a x => φ (f a) fun i => x (v (a, i)) := by
  have hv' : Computable fun q : α × ℕ => if q.2 = 0 then 0 else v (q.1, q.2 - 1) + 1 :=
    w823596.w686899.v947633 (w823596.w686899.w432057 Computable.snd (Computable.const 0)) (Computable.const 0) (by fun_prop)
  exact w650567 (D.comp hφ hf hv') fun a x => by simp

theorem w924486 {φ : β → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) : v425721 fun b x => φ b fun i => x (i + 1) :=
  w481012 D (f := id) (v := fun q : β × ℕ => q.2 + 1) hφ Computable.id (by fun_prop)

theorem w721999 {φ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) : v425721 fun (p : α × Unit) x => φ p.1 x :=
  w481012 D (f := Prod.fst) (v := Prod.snd) hφ Computable.fst Computable.snd

theorem w399643 {φ ψ : α → (ℕ → ℂ) → ℂ} {b : α → Prop} [DecidablePred b] (hb : ComputablePred b)
    (hφ : v425721 φ) (hψ : v425721 ψ) : v425721 fun a x => if b a then φ a x else ψ a x := by
  refine w650567 (D.or (D.and (D.pure hb) hφ) (D.and (D.pure hb.not) hψ)) fun a x => ?_
  by_cases h : b a <;> simp [h]

theorem w525280 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v425721 fun (p : α × Bool) x => bif p.2 then φ p.1 x else ψ p.1 x := by
  refine w087431 (w399643 D (b := fun p : α × Bool => p.2 = true)
    (w823596.w686899.w432057 Computable.snd (Computable.const true))
    (w481012 D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (w481012 D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hψ Computable.fst Computable.snd)) fun p x => ?_
  obtain ⟨a, _ | _⟩ := p <;> rfl

theorem v537254 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop} (hφ : v425721 φ)
    (hl : Computable l) (hQ : v750849 Q) :
    v750849 fun a x => ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (w392675 x y) := by
  have w573381 : Computable fun q : (α × β) × ℕ => if q.2 = 0 then 2 * encode q.1.2 + 1 else 2 * (q.2 - 1) :=
    w823596.w686899.v947633 (w823596.w686899.w432057 Computable.snd (Computable.const 0)) (by fun_prop) (by fun_prop)
  have h1 : v750849 fun (p : α × β) z => z (2 * encode p.2 + 1) = φ p fun j => z (2 * j) :=
    w650567 (D.comp (f := id) hφ Computable.id w573381) fun p z => by simp
  have h2 : v750849 fun a z => (∀ b ∈ l a, z (2 * encode b + 1) = φ (a, b) fun j => z (2 * j)) ∧ Q a z :=
    D.and (D.all h1 hl) hQ
  refine D.ex (R := fun a x y => (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (w392675 x y))
    (w650567 h2 fun a z => ?_)
  rw [w874091]

theorem w757615 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop}
    {ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hl : Computable l) (hQ : v750849 Q)
    (h : ∀ a x, x 0 = ψ a (fun i => x (i + 1)) ↔
      ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) fun i => x (i + 1)) ∧ Q a (w392675 x y)) : v425721 ψ :=
  w650567 (v537254 D (w924486 D hφ) hl hQ) fun a x => (h a x).symm

theorem w640109 {P : α → v107705} (hP : Computable P) : v750849 fun a z => (P a).val z = 0 :=
  w650567 (D.zero (p := fun a => (P a).val X) ⟨P, hP, fun _ => rfl⟩).1 fun a z => by rw [w134314]

theorem w409246 (w686387 : w173926) (P : MvPolynomial ℕ ℤ) : v750849 fun (_ : α) z => aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (w686387 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).1

theorem w693357 (w686387 : w173926) (P : MvPolynomial ℕ ℤ) :
    v750849 fun (_ : α) z => ¬ aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (w686387 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).2

end w955207

end w439130.w824234
