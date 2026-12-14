import P.M02027

noncomputable section

namespace w439130.w824234

open MvPolynomial V.w052580 Encodable w525255

namespace w955207

variable {α β : Type} [Primcodable α] [Primcodable β] (D : w717639)
include D

theorem w031492 (w686387 : w173926) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : v425721 φ) (hψ : v425721 ψ) :
    v310521 fun a x => φ a x = ψ a x := by
  have h2 := w525280 D hφ hψ
  refine ⟨w650567 (v537254 D h2 (l := fun _ => [true, false]) (Computable.const _)
      (w409246 D w686387 (X 3 - X 1))) fun a x => ?_,
    w650567 (v537254 D h2 (l := fun _ => [true, false]) (Computable.const _)
      (w693357 D w686387 (X 3 - X 1))) fun a x => ?_⟩
  · simp only [map_sub, aeval_X, w670021, w231015, sub_eq_zero]
    exact w367020 (G := fun u v => u = v)
  · simp only [map_sub, aeval_X, w670021, w231015, sub_eq_zero]
    exact w367020 (G := fun u v => ¬ u = v)

omit D in
theorem w020652 {R : α → (ℕ → ℂ) → Prop} (hR : v310521 R) : v310521 fun a x => ¬ R a x :=
  ⟨hR.2, w650567 hR.1 fun _ _ => not_not.symm⟩

theorem w214113 {R S : α → (ℕ → ℂ) → Prop} (hR : v310521 R) (hS : v310521 S) :
    v310521 fun a x => R a x ∧ S a x :=
  ⟨D.and hR.1 hS.1, w650567 (D.or hR.2 hS.2) fun _ _ => not_and_or.symm⟩

theorem w784992 {R S : α → (ℕ → ℂ) → Prop} (hR : v310521 R) (hS : v310521 S) :
    v310521 fun a x => R a x ∨ S a x :=
  ⟨D.or hR.1 hS.1, w650567 (D.and hR.2 hS.2) fun _ _ => not_or.symm⟩

theorem w277035 {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : v310521 R) (hl : Computable l) :
    (v310521 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ v310521 fun a x => ∃ b ∈ l a, R (a, b) x :=
  ⟨⟨D.all hR.1 hl, w650567 (D.any hR.2 hl) fun _ _ => by simp⟩,
    ⟨D.any hR.1 hl, w650567 (D.all hR.2 hl) fun _ _ => by simp⟩⟩

theorem w574265 {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (hR : v310521 R) (hn : Computable n) :
    (v310521 fun a x => ∀ i < n a, R (a, i) x) ∧ v310521 fun a x => ∃ i < n a, R (a, i) x := by
  obtain ⟨h1, h2⟩ := w277035 D hR (w823596.w686899.v377363 hn)
  exact ⟨⟨w650567 h1.1 fun _ _ => by simp, w650567 h1.2 fun _ _ => by simp⟩,
    ⟨w650567 h2.1 fun _ _ => by simp, w650567 h2.2 fun _ _ => by simp⟩⟩

theorem w318518 {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {R : α × β → (ℕ → ℂ) → Prop}
    (he : w026761 e) (hR : v750849 R) :
    (v750849 fun a x => ∀ i, R (a, e a i) x) ∧ v750849 fun a x => ∃ i, R (a, e a i) x := by
  obtain ⟨L, hL, w649543⟩ := he
  have hmem : ∀ a b, b ∈ L a ↔ ∃ i, e a i = b := fun a b => by
    rw [← Multiset.mem_coe, w649543]
    simp
  refine ⟨w650567 (D.all hR hL) fun a x => ?_, w650567 (D.any hR hL) fun a x => ?_⟩
  · simp only [hmem, forall_exists_index, forall_apply_eq_imp_iff]
  · simp only [hmem, exists_exists_eq_and]

end w955207

theorem w897952 : w955207 := fun w686387 w473844 D =>
  { comp := fun hφ hf w573381 => w955207.w481012 D hφ hf w573381
    var := fun hf => w955207.w413169 D w473844 hf
    int := fun hf => w955207.w163274 D w473844 hf
    val := fun hc hφ => w955207.w092556 D w473844 hc hφ
    add := fun hφ hψ => w955207.w850486 D w686387 hφ hψ
    sub := fun hφ hψ => w955207.w990796 D w686387 hφ hψ
    mul := fun hφ hψ => w955207.w031934 D w686387 hφ hψ
    div := fun hφ hψ => w955207.w561677 D w686387 hφ hψ
    pow := fun hφ hn => w955207.w491350 D w473844 hφ hn
    ite := fun hb hφ hψ => w955207.w399643 D hb hφ hψ
    cons := fun hφ hψ => w955207.w760192 D hφ hψ
    pick := fun hT hψ => w955207.w776194 D w473844 hT hψ
    sum := fun hφ hl => w955207.w578865 D hφ hl
    prod := fun hφ hl => w955207.w987991 D hφ hl
    det := fun hn hφ => w955207.w834392 D w473844 hn hφ
    w439389 := fun he hφ => w955207.w237019 D he hφ
    eq := fun hφ hψ => w955207.w031492 D w686387 hφ hψ
    not := fun hR => w955207.w020652 hR
    and := fun hR hS => w955207.w214113 D hR hS
    or := fun hR hS => w955207.w784992 D hR hS
    w559768 := fun hR hl => w955207.w277035 D hR hl
    below := fun hR hn => w955207.w574265 D hR hn
    w400123 := fun he hR => w955207.w318518 D he hR }

end w439130.w824234
