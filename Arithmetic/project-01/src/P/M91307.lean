import P.M68509
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace w258468.w213030
open MvPolynomial w419881.w688233 w341306.w618655.w963808
open w341306.w618655 (w787591 w851393 v810589 v375591 w310941 v511422 w641148)

section w395860
variable {ι : Type} [Fintype ι] {s r : ℕ} (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ)
def w645496 (A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ) : Prop := q (some i) = 0 ∧
  (∀ j, ∃ v', v375591 n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧ eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def w260135 : Prop := (∀ l, w851393 n y (a l)) ∧ (∀ o, w851393 n y (q o)) ∧ (∀ o, w787591 n (Sum.elim a η) (η' o)) ∧ (∀ o, w787591 n (Sum.elim a η') (η o)) ∧
  (∃ χ, w201609 n y χ ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0) ∧
  ∃ A, w201609 n y A ∧ ∃ B, w201609 n y B ∧ eval q B ≠ 0 ∧ ∃ i v, w645496 n η m f a η' q A B i v
theorem w160766 : (∃ a η' q, w260135 n y η m f a η' q) ↔ w497977 n y η m f :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3, h4, ⟨χ, c1, c2, w915672, w905775, w383179⟩, A, w929975, B, w010438, h5, i, v, w911673⟩ => ⟨χ, A, B, i, v, h1, fun o => ⟨h2 o, h3 o⟩, h4, c1, w929975, w010438, c2, w915672, w905775, w383179, h5, w911673⟩,
      fun ⟨χ, A, B, i, v, h1, h2, h4, c1, w929975, w010438, c2, w915672, w905775, w383179, h5, w911673⟩ =>
        ⟨h1, fun o => (h2 o).1, fun o => (h2 o).2, h4, ⟨χ, c1, c2, w915672, w905775, w383179⟩, A, w929975, B, w010438, h5, i, v, w911673⟩⟩
end w395860

structure w675108 (Γ : w632472) (n m s r : Γ.α → ℕ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) (f : Γ.α → ℂ) (c : ∀ a, Fin (n a) → ℂ) (η' q : ∀ a, Option (Fin (r a)) → ℂ) : Prop where
  hn : w417231 Γ n
  hm : w417231 Γ m
  hs : w417231 Γ s
  hr : w417231 Γ r
  hη : w295602 Γ η
  hf : w193074 Γ f
  hc : w295602 Γ c
  w018422 : w295602 Γ η'
  hq : w295602 Γ q

variable {Γ : w632472} {ι κ : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, w707904 (κ a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {n m s r : Γ.α → ℕ} {y : ∀ a, ι a → ℂ}
  {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} {f : Γ.α → ℂ} {c : ∀ a, Fin (n a) → ℂ} {η' q : ∀ a, Option (Fin (r a)) → ℂ} (K : w419881.w688233.w032377)
include K
theorem w065349 (t : w568236 Γ ι) (t' : w568236 Γ κ) (hn : w417231 Γ n) (hy : w295602 Γ y) {Φ : ∀ a, MvPolynomial (κ a) ℂ → Prop}
    (h : ∀ Δ σ, v838904 Γ Δ σ → ∀ P : ∀ z, MvPolynomial (κ (σ z)) ℂ, w309431 Δ P → w418122 Δ fun z => Φ (σ z) (P z)) : w418122 Γ fun a => ∃ P, w201609 (n a) (y a) P ∧ Φ a P := by
  have w := w793956 K (w465199 K t') hn
  refine v694194 (w746138 K w (Φ := fun a x => (∀ l, w851393 (n a) (y a) (x l)) ∧ Φ a (v752736 x)) fun Δ σ μ x hx => ?_)
    fun _ => ⟨fun ⟨x, h1, h2⟩ => ⟨_, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, e⟩, h2⟩ => ⟨x, h1, e ▸ h2⟩⟩
  have t₁ := v685860 K μ t
  have t₂ := v685860 K μ t'
  have w₁ := v685860 K μ w
  have n₁ := w408590 K μ hn
  have y₁ := w427383 K μ hy
  have a1 := w811987 K t₁ w₁ n₁ y₁ hx
  have p := w077763 K t₂ n₁ hx
  have a2 := h Δ σ μ _ p
  exact (w464246 K a1 a2 :)

variable (D : w675108 Γ n m s r η f c η' q)
include D
theorem w283608 {Δ : w632472} {σ : Δ.α → Γ.α} (μ : v838904 Γ Δ σ) : w675108 Δ (fun z => n (σ z)) (fun z => m (σ z)) (fun z => s (σ z)) (fun z => r (σ z)) (fun z => η (σ z))
    (fun z => f (σ z)) (fun z => c (σ z)) (fun z => η' (σ z)) fun z => q (σ z) :=
  ⟨(w408590 K μ D.hn :), (w408590 K μ D.hm :), (w408590 K μ D.hs :), (w408590 K μ D.hr :), (w427383 K μ D.hη :), (v401834 K μ D.hf :), (w427383 K μ D.hc :), (w427383 K μ D.w018422 :), (w427383 K μ D.hq :)⟩
theorem w931698 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : w309431 Γ A) (hB : w309431 Γ B) {i : ∀ a, Fin (r a)} (hi : w063846 Γ i) {v : ∀ a, Fin (r a) → Fin (r a) → ℂ} (w573381 : w892880 Γ v) :
    w418122 Γ fun a => w645496 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) (i a) (v a) := by
  have yr := w869698 K D.hr
  have w040275 := w869698 K D.hn
  have yo := w465199 K yr
  have w660904 := w942729 K w040275 yr
  have w233073 := w853378 K hi
  have a1 := w317680 K (w820234 K D.hq w233073)
  have z := v602622 K w040275 D.hc (w352945 K D.w018422)
  have e := v958399 K D.hη
  have hv' : w295602 Γ fun a (p : Fin (r a) × Fin (r a)) => v a p.1 p.2 := w573381
  have a2 : w418122 Γ fun a => ∀ j, ∃ v', v375591 (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j)) :=
    w405410 K yr (Φ := fun a j => ∃ v', v375591 (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j))) fun Δ σ μ j hj => by
      have n₁ := v685860 K μ w040275
      refine w746138 K n₁ (Φ := fun w v' => v375591 (n (σ w)) (Sum.elim (c (σ w)) (η' (σ w) ∘ some)) (η (σ w) (.inr (j w))) (Sum.elim v' (v (σ w) · (j w)))) fun Θ θ μ' v' hx => ?_
      have M := v879687 K μ μ'
      have s₂ := v685860 K M w660904
      have y₂ := v685860 K M w040275
      have n₂ := w408590 K M D.hn
      have z₂ := w427383 K M z
      have j₂ := w479058 K μ' hj
      have e₂ := w002448 K M e j₂
      have v₂ := w427383 K M hv'
      have v₃ := w250341 K v₂ j₂
      have w093647 := v602622 K y₂ hx v₃
      have a := w718318 K s₂ n₂ z₂ e₂ w093647
      exact a
  have d := (w341306.w618655.w857470 K).2.2.2 Γ r (fun a p => v a p.1 p.2) D.hr hv'
  have a3 := w465306 K (w801414 K yo hB D.w018422) (w716089 K (w716089 K (w716089 K (w820234 K D.w018422 w233073) (w801414 K yo hA D.w018422)) D.hf) (w829698 K d D.hm))
  have a := w464246 K a1 (w464246 K a2 a3)
  exact a
theorem w751833 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : w309431 Γ A) (hB : w309431 Γ B) :
    w418122 Γ fun a => ∃ i v, w645496 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) i v := by
  have yr := w869698 K D.hr
  refine w031658 K yr fun Δ σ μ i hi => ?_
  have y₁ := v685860 K μ yr
  refine w994915 K y₁ y₁ fun Θ θ μ' v w573381 => ?_
  have M := v879687 K μ μ'
  have D' := w283608 K D M
  have A' := w978985 K M hA
  have B' := w978985 K M hB
  have i' := w479058 K μ' hi
  have a := w931698 K D' A' B' i' w573381
  exact a
theorem w141402 (t : w568236 Γ ι) (hy : w295602 Γ y) : w418122 Γ fun a => w260135 (n a) (y a) (η a) (m a) (f a) (c a) (η' a) (q a) := by
  have yr := w869698 K D.hr
  have w040275 := w869698 K D.hn
  have yo := w465199 K yr
  have ye := w942729 K (w869698 K D.hs) yr
  have a1 := w811987 K t w040275 D.hn hy D.hc
  have a2 := w811987 K t yo D.hn hy D.hq
  have a3 := w950658 K (w942729 K w040275 ye) yo D.hn (v602622 K w040275 D.hc D.hη) D.w018422
  have w560602 := w950658 K (w942729 K w040275 yo) ye D.hn (v602622 K w040275 D.hc D.w018422) D.hη
  have w531508 := w065349 K t yo D.hn hy (Φ := fun a χ => Irreducible χ ∧ eval (η' a) χ = 0 ∧ eval (q a) χ = 0 ∧ eval (q a) (pderiv none χ) ≠ 0) fun Δ σ μ χ hχ => by
    have D' := w283608 K D μ
    have o := v685860 K μ yo
    have w747348 := ((K.w455305 Δ _ o).2 χ hχ).2.2
    have w583709 := w317680 K (w801414 K o hχ D'.w018422)
    have w462446 := w317680 K (w801414 K o hχ D'.hq)
    have d := w113901 K o hχ (w960033 K (Γ := Δ) (ι := fun z => Fin (r (σ z))))
    have w810668 := o153732 K (w317680 K (w801414 K o d D'.hq))
    have a := w464246 K w747348 (w464246 K w583709 (w464246 K w462446 w810668))
    exact a
  have w142267 := w065349 K t yo D.hn hy (Φ := fun a A => ∃ B, w201609 (n a) (y a) B ∧ eval (q a) B ≠ 0 ∧ ∃ i v, w645496 (n a) (η a) (m a) (f a) (c a) (η' a) (q a) A B i v) fun Δ σ μ A hA => by
    have t₁ := v685860 K μ t
    have o₁ := v685860 K μ yo
    have n₁ := w408590 K μ D.hn
    have y₁ := w427383 K μ hy
    have a := w065349 K t₁ o₁ n₁ y₁ (Φ := fun z B => eval (q (σ z)) B ≠ 0 ∧
      ∃ i v, w645496 (n (σ z)) (η (σ z)) (m (σ z)) (f (σ z)) (c (σ z)) (η' (σ z)) (q (σ z)) (A z) B i v) fun Θ θ μ' B hB => by
      have M := v879687 K μ μ'
      have D' := w283608 K D M
      have o := v685860 K M yo
      have A' := w978985 K μ' hA
      have w747348 := o153732 K (w317680 K (w801414 K o hB D'.hq))
      have w583709 := w751833 K D' A' hB
      have a := w464246 K w747348 w583709
      exact a
    exact a
  have a := w464246 K a1 (w464246 K a2 (w464246 K a3 (w464246 K w560602 (w464246 K w531508 w142267))))
  exact a
omit D in
theorem w315378 (t : w568236 Γ ι) (hn : w417231 Γ n) (hm : w417231 Γ m) (hs : w417231 Γ s) (hr : w417231 Γ r) (hy : w295602 Γ y) (hη : w295602 Γ η) (hf : w193074 Γ f) :
    w418122 Γ fun a => w497977 (n a) (y a) (η a) (m a) (f a) := by
  have w040275 := w869698 K hn
  have yo := w465199 K (w869698 K hr)
  refine v694194 ?_ fun a => w160766 (n a) (y a) (η a) (m a) (f a)
  refine w746138 K w040275 fun Δ₁ σ₁ m₁ c hc => ?_
  have o₁ := v685860 K m₁ yo
  refine w746138 K o₁ fun Δ₂ σ₂ m₂ η' w018422 => ?_
  have o₂ := v685860 K m₂ o₁
  refine w746138 K o₂ fun Δ σ m₃ q hq => ?_
  have M₂ := v879687 K m₂ m₃
  have M := v879687 K m₁ M₂
  have t' := v685860 K M t
  have y' := w427383 K M hy
  have D : w675108 Δ (fun z => n (σ₁ (σ₂ (σ z)))) (fun z => m (σ₁ (σ₂ (σ z)))) (fun z => s (σ₁ (σ₂ (σ z)))) (fun z => r (σ₁ (σ₂ (σ z)))) (fun z => η (σ₁ (σ₂ (σ z))))
      (fun z => f (σ₁ (σ₂ (σ z)))) (fun z => c (σ₂ (σ z))) (fun z => η' (σ z)) q :=
    ⟨(w408590 K M hn :), (w408590 K M hm :), (w408590 K M hs :), (w408590 K M hr :), (w427383 K M hη :), (v401834 K M hf :), (w427383 K M₂ hc :), (w427383 K m₃ w018422 :), hq⟩
  have a := w141402 K D t' y'
  exact a
end w258468.w213030

theorem w258468.w213030.w860711 (w537204 : w419881.w688233.w032377) : w258468.w374076 := fun _ _ _ _ t _ _ _ _ _ _ _ hn hm hs hr hy hη hf => w258468.w213030.w315378 w537204 t hn hm hs hr hy hη hf
