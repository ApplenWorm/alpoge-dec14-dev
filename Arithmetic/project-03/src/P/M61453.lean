module
public import P.M93135

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open MvPolynomial w439130.V.w618655
open Fintype (card)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w903527 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} {f : σ → τ}
    (hf : Function.Injective f) (hP : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

private theorem w302706 {σ : Type} {g : ℕ} {a b : σ} (hab : a ≠ b) (hg : 1 ≤ g) :
    v992012 g (X a - X b : MvPolynomial σ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp [totalDegree_X, hg]), ?_⟩
  have hsub : (X a - X b : MvPolynomial σ ℤ).support ⊆
      {Finsupp.single a 1, Finsupp.single b 1} := fun m hm => by
    have := support_sub σ (X a : MvPolynomial σ ℤ) (X b) hm
    simp only [support_X, Finset.mem_union, Finset.mem_singleton] at this
    simpa using this
  have w713276 : Finsupp.single a 1 ≠ Finsupp.single b 1 := fun h =>
    hab ((Finsupp.single_left_inj one_ne_zero).1 h)
  calc ∑ m ∈ (X a - X b : MvPolynomial σ ℤ).support, ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs
      ≤ ∑ m ∈ {Finsupp.single a 1, Finsupp.single b 1},
          ((X a - X b : MvPolynomial σ ℤ).coeff m).natAbs := Finset.sum_le_sum_of_subset hsub
    _ = 2 := by simp [Finset.sum_pair w713276, coeff_X, w713276, w713276.symm]
    _ ≤ 2 ^ g := by simpa using Nat.pow_le_pow_right two_pos hg

private theorem w786951 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : 2 * b < G b := by
  have h₁ := hG.2 b
  have h₂ : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private def w301160 (c : ℕ) (B : ℕ → ℕ) {μ ι : Type} (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (t : ι → F), c ≤ g → w292010 g S → v992012 g D → w922406 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), w292010 (B g) S' ∧
      v992012 (B g) D' ∧ w922406 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧
      ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
        (y : μ → WittVector p K), w090242 S' D' y → ∃ x, w090242 S D x ∧ x ∘ e = y

private theorem w622964 {c c' : ℕ} {B B' : ℕ → ℕ} {μ ι : Type} {e : μ → ι}
    (h : w301160 c B e) (hc : c ≤ c') (hB : ∀ g, c' ≤ g → B g ≤ B' g) :
    w301160 c' B' e := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', w918091, w860464, hl⟩ := h F g S D t (hc.trans hg) hS hD h0 h1
  exact ⟨S', D', fun q hq => w586498 (hB g hg) (hS' q hq), w586498 (hB g hg) hD',
    w918091, w860464, hl⟩

private theorem w016406 {c₁ c₂ : ℕ} {B₁ B₂ : ℕ → ℕ} {μ κ ι : Type} {e₁ : μ → κ}
    {e₂ : κ → ι} (h₁ : w301160 c₁ B₁ e₁) (h₂ : w301160 c₂ B₂ e₂)
    (hc : ∀ g, c₂ ≤ g → c₁ ≤ B₂ g) : w301160 c₂ (B₁ ∘ B₂) (e₂ ∘ e₁) := by
  intro F _ _ g S D t hg hS hD h0 h1
  obtain ⟨S₁, D₁, hS₁, w731726, w610809, w425847, hl₁⟩ := h₂ F g S D t hg hS hD h0 h1
  obtain ⟨S', D', hS', hD', w918091, w860464, hl⟩ := h₁ F (B₂ g) S₁ D₁ (t ∘ e₂) (hc g hg) hS₁ w731726 w610809 w425847
  refine ⟨S', D', hS', hD', w918091, w860464, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x₁, hx₁, rfl⟩ := hl p K y hy
  obtain ⟨x, hx, rfl⟩ := hl₁ p K x₁ hx₁
  exact ⟨x, hx, rfl⟩

private theorem w389620 (c : ℕ) {μ ι : Type} (φ : μ ≃ ι) : w301160 c id φ := by
  intro F _ _ g S D t _ hS hD h0 h1
  refine ⟨rename φ.symm '' S, rename φ.symm D, ?_, w903527 φ.symm.injective hD, ?_, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact w903527 φ.symm.injective (hS q hq)
  · rintro _ ⟨q, hq, rfl⟩
    simpa [aeval_rename, Function.comp_def] using h0 q hq
  · simpa [aeval_rename, Function.comp_def] using h1
  · rintro p _ K _ _ _ y ⟨hy0, hy1⟩
    refine ⟨y ∘ φ.symm, ⟨fun q hq => ?_, ?_⟩, funext fun m => by simp⟩
    · simpa [aeval_rename] using hy0 _ ⟨q, hq, rfl⟩
    · simpa [aeval_rename] using hy1

private theorem w739602 {c : ℕ} {B : ℕ → ℕ} {μ ι : Type} (e : μ → ι)
    (h : w301160 c B (Sum.inl : μ → μ ⊕ ι)) : w301160 (max c 1) B e := by
  intro F _ _ g S D t hg hS hD h0 h1
  let S₂ : Set (MvPolynomial (μ ⊕ ι) ℤ) :=
    rename Sum.inr '' S ∪ Set.range fun m => X (Sum.inl m) - X (Sum.inr (e m))
  have hS₂ : w292010 g S₂ := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · exact w903527 Sum.inr_injective (hS q hq)
    · exact w302706 Sum.inl_ne_inr (le_of_max_le_right hg)
  have w312446 : w922406 S₂ (Sum.elim (t ∘ e) t) := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨m, rfl⟩)
    · simpa [aeval_rename] using h0 q hq
    · simp
  obtain ⟨S', D', hS', hD', w918091, w860464, hl⟩ := h F g S₂ (rename Sum.inr D) _
    (le_of_max_le_left hg) hS₂ (w903527 Sum.inr_injective hD) w312446
    (by simpa [aeval_rename] using h1)
  refine ⟨S', D', hS', hD', w918091, w860464, fun p _ K _ _ _ y hy => ?_⟩
  obtain ⟨x, ⟨hx0, hx1⟩, rfl⟩ := hl p K y hy
  refine ⟨x ∘ Sum.inr, ⟨fun q hq => ?_, ?_⟩, funext fun m => ?_⟩
  · simpa [aeval_rename] using hx0 _ (Or.inl ⟨q, hq, rfl⟩)
  · simpa [aeval_rename] using hx1
  · exact (sub_eq_zero.1 (by simpa using hx0 _ (Or.inr ⟨m, rfl⟩))).symm

private theorem w736238 {G : ℕ → ℕ} (hG : w767388 G) (hE : w506806 G) (n : ℕ)
    (μ : Type) [Fintype μ] :
    w301160 (2 * (card μ + n)) G^[n] (Sum.inl : μ → μ ⊕ Fin n) := by
  induction n with
  | zero => exact w389620 _ (Equiv.sumEmpty μ (Fin 0)).symm
  | succ n ih =>
    let φ : Option (μ ⊕ Fin n) ≃ μ ⊕ Fin (n + 1) :=
      (Equiv.optionEquivSumPUnit.{0} (μ ⊕ Fin n)).trans <|
      (Equiv.sumAssoc _ _ _).trans <| Equiv.sumCongr (Equiv.refl μ) <|
        (Equiv.optionEquivSumPUnit.{0} (Fin n)).symm.trans (finSuccEquiv n).symm
    have w424931 : w301160 (card (μ ⊕ Fin n) + card (Option (μ ⊕ Fin n))) G some :=
      hE (μ ⊕ Fin n)
    have h := w016406 ih (w016406 w424931 (w389620 _ φ)
      fun _ hg => hg) fun g hg => by
        have := w786951 hG g
        simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin] at hg
        simp only [Function.comp_apply, id_eq]
        omega
    have w990265 : (φ ∘ some) ∘ (Sum.inl : μ → μ ⊕ Fin n) = Sum.inl := funext fun _ => by simp [φ]
    rw [w990265] at h
    refine w622964 h ?_ fun g _ => (Function.iterate_succ_apply G n g).ge
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_fin]
    omega

theorem w120769 : w036368 := by
  intro G G' w513829 hE μ ι _ _ e
  have hG := w513829.1
  let φ : μ ⊕ Fin (card ι) ≃ μ ⊕ ι := Equiv.sumCongr (Equiv.refl μ) (Fintype.equivFin ι).symm
  have h₁ := w016406 (w736238 hG hE (card ι) μ) (w389620 _ φ)
    fun _ hg => hg
  have w990265 : φ ∘ (Sum.inl : μ → μ ⊕ Fin (card ι)) = Sum.inl := funext fun _ => rfl
  rw [w990265] at h₁
  have w109820 : w301160 (card μ + card ι) G (Equiv.refl ι) :=
    w622964 (w389620 _ (Equiv.refl ι)) le_rfl fun g _ =>
      (by have := w786951 hG g; simp only [id_eq]; omega)
  have h₂ := w016406 (w739602 e h₁) w109820 fun g hg => by
    have := w786951 hG g
    exact max_le (by omega) (by omega)
  refine w622964 h₂ le_rfl fun g hg => ?_
  have hg' : g ≤ G g := by have := w786951 hG g; omega
  have hmono := hG.1.monotone_iterate_of_le_map hg'
  have w832365 : G g ≤ G^[99] g := by simpa using hmono (show 1 ≤ 99 by norm_num)
  calc ((G^[card ι] ∘ id) ∘ G) g = G^[card ι + 1] g := (Function.iterate_succ_apply G _ g).symm
    _ ≤ G^[G^[99] g] g := hmono (by have := w786951 hG g; omega)
    _ ≤ G' g := by simpa [w126701] using w513829.2 g

end w439130.w250134.w618655
