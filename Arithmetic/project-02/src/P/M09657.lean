module
public import P.M20649
public import P.M07011
public import P.M19231
import P.M54223

@[expose] public section

noncomputable section

open w357961 NumberField Module w351061 w439130.V.w618655
open w439130.v896959 (w627752)

namespace w439130.w250134

variable {Γ : ℕ → ℕ} {F φ : Type} [Field F] [NumberField F] [Finite φ] {J : ℝ}

theorem w843178 (hΓ : w436634 Γ) {ι : Type} [Finite ι] {x : ι → F} {i b : ℕ}
    (hd : finrank ℚ F ≤ Γ^[i] b) (w513829 : 1 ≤ J) (hι : Nat.card ι ≤ Γ^[i] b) (hφ : Nat.card φ ≤ Γ^[i] b)
    (h₀ : 0 ∈ Set.range x) {Z : φ → Set (MvPolynomial ι ℤ)} {β : φ → MvPolynomial ι ℤ}
    (w512847 : ∀ f, ∀ r ∈ Z f, (w211514 ι).size r ≤ Γ^[i] b ∧ MvPolynomial.aeval x r ∈ Set.range x ∧
      (w438057 F J).size (MvPolynomial.aeval x r) ≤ Γ^[i] b)
    (hβ : ∀ f, (w211514 ι).size (β f) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ∈ Set.range x ∧
      (w438057 F J).size (MvPolynomial.aeval x (β f)) ≤ Γ^[i] b ∧ MvPolynomial.aeval x (β f) ≠ 0)
    (w694793 : w105708 (Γ^[i] b)
      (fun f => Ideal.Quotient.mk (Ideal.span (w875362 x (Γ^[i + 2] b))) '' Z f)
      fun f => Ideal.Quotient.mk (Ideal.span (w875362 x (Γ^[i + 2] b))) (β f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : w627752 F ≤ J / (Γ^[i + 3] b : ℕ))
    (hw : ∀ l, ∀ r ∈ Z (w l), l (MvPolynomial.aeval x r) ≤ 1)
    (hu : ∀ v, ∀ r ∈ Z (u v), v (MvPolynomial.aeval x r) ≤ Real.exp (J / (Γ^[i + 3] b : ℕ))) :
    w136331 (fun f => MvPolynomial.aeval x (β f)) u w < J / (Γ^[i + 2] b : ℕ) := by
  classical
  have hG := hΓ.1
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype φ := Fintype.ofFinite φ
  set I := Ideal.span (w875362 x (Γ^[i + 2] b))
  have hX : ∀ l r, (w211514 ι).size r ≤ Γ^[i] b → MvPolynomial.aeval x r = x l →
      Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r :=
    fun l r hr w573582 => (w037724 x (Γ^[i + 2] b)).eq hG (i := i + 1) ((w696973 l).trans hG.v207317)
      (hG.up hr (by omega)) (by simp [w573582])
  have w266882 : ∀ l r, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r →
      x l = MvPolynomial.aeval x r := fun l r h => by
    have h' := w260691 x (Γ^[i + 2] b) _ (Ideal.Quotient.eq.1 h)
    rwa [map_sub, MvPolynomial.aeval_X, sub_eq_zero] at h'
  choose β' hβ' using fun f => (hβ f).2.1
  obtain ⟨o, ho⟩ := h₀
  let z : φ → ι → ι := fun f l =>
    if ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r then l else o
  have w147078 : ∀ f l, (∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r) → z f l = l :=
    fun f l h => by simp only [z, h, ↓reduceIte]
  have hz : ∀ f l, x (z f l) = 0 ∨ ∃ r ∈ Z f, x (z f l) = MvPolynomial.aeval x r := fun f l => by
    by_cases h : ∃ r ∈ Z f, Ideal.Quotient.mk I (MvPolynomial.X l) = Ideal.Quotient.mk I r
    · obtain ⟨r, hr, hlr⟩ := h
      exact Or.inr ⟨r, hr, by rw [w147078 f l ⟨r, hr, hlr⟩]; exact w266882 l r hlr⟩
    · exact Or.inl (by simp only [z, h, ↓reduceIte, ho])
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have w774704 : ∀ y : F, (w438057 F J).size y ≤ Γ^[i] b → ht y ≤ ((Γ^[i + 2] b : ℕ) : ℝ) * J := fun y hy => by
    rw [w165395, max_eq_right w513829] at hy
    exact hy.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hG.w324033 (by omega) le_rfl)) w632629)
  have hs : Γ (Γ^[i + 2] b) = Γ^[i + 3] b := (Function.iterate_succ_apply' Γ (i + 2) b).symm
  have hpf : w129244 I z β' (Γ^[i + 2] b) := by
    refine w105708.w846054 (Z := fun f => Ideal.Quotient.mk I '' Z f) ?_ ?_
    · intro p _ hp x₀
      obtain ⟨Φ, w120671, hΦ⟩ := w694793.mono (hG.w324033 (by omega) le_rfl) p hp x₀
      exact ⟨Φ, w120671, fun f => by dsimp only; rw [hX (β' f) (β f) (hβ f).1 (hβ' f).symm]; exact hΦ f⟩
    · rintro f _ ⟨r, hr, rfl⟩
      obtain ⟨l, hl⟩ := (w512847 f r hr).2.1
      have hlr := hX l r (w512847 f r hr).1 hl.symm
      exact ⟨l, by dsimp only; rw [w147078 f l ⟨r, hr, hlr⟩]; exact hlr⟩
  have key := hΓ.2 ι ι φ (w875362 x (Γ^[i + 2] b)) z β' (Γ^[i + 2] b)
    (lt_of_lt_of_le Nat.one_pos hG.v207317) (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hι (by omega))
    (by rw [← Nat.card_eq_fintype_card]; exact hG.up hφ (by omega)) (fun q hq => hq.1) hpf F
    (hG.up hd (by omega)) J x u w (by rw [hs]; exact hD) (w260691 x _)
    (fun f l => (hz f l).elim (fun h => w774704 _ (by rw [h]; simp))
      fun ⟨r, hr, h⟩ => w774704 _ (by rw [h]; exact (w512847 f r hr).2.2))
    (fun f => w774704 _ (by rw [hβ' f]; exact (hβ f).2.2.1)) (fun f => by rw [hβ' f]; exact (hβ f).2.2.2)
    (fun l k => (hz (w l) k).elim (fun h => by rw [h]; simp) fun ⟨r, hr, h⟩ => by rw [h]; exact hw l r hr)
    (fun v k => (hz (u v) k).elim (fun h => by rw [h]; simpa using (Real.exp_pos _).le)
      fun ⟨r, hr, h⟩ => by rw [h, hs]; exact hu v r hr)
  have e : (fun f => MvPolynomial.aeval x (β f)) = fun f => x (β' f) := funext fun f => (hβ' f).symm
  rw [e]
  exact key

theorem w393478 (hΓ : w436634 Γ) {i b : ℕ} (hb : 0 < b) (hd : finrank ℚ F ≤ Γ^[i] b)
    (w513829 : 1 ≤ J) (hφ : Nat.card φ ≤ Γ^[i] b) {Z : φ → Set F} {β : φ → F} {W : Set F}
    (hW : W.encard ≤ (Γ^[i] b : ℕ)) (hcard : ∀ f, (Z f).encard ≤ (Γ^[i] b : ℕ))
    (w512847 : ∀ f, ∀ z ∈ Z f, (w438057 F J).size z ≤ Γ^[i] b) (hβ : ∀ f, (w438057 F J).size (β f) ≤ Γ^[i] b)
    (hβ₀ : ∀ f, β f ≠ 0)
    (hlift : ∀ (R : Type) [CommRing R] (ν : v100803 R) (ρ : R →+* F), ν.v105761 ρ W →
      ∃ (Z₀ : φ → Set R) (β₀ : φ → R), (∀ f, ρ '' Z₀ f = Z f) ∧ (∀ f, ρ (β₀ f) = β f) ∧
        (∀ f, ∀ r ∈ Z₀ f, ν.size r ≤ Γ^[i] b) ∧ (∀ f, ν.size (β₀ f) ≤ Γ^[i] b) ∧
        ∀ (A : Type) [CommRing A] (π : R →+* A), w405588 ν (Γ^[i] b) π ρ →
          w105708 (Γ^[i] b) (fun f => π '' Z₀ f) fun f => π (β₀ f))
    (u : InfinitePlace F → φ) (w : FinitePlace F → φ) (hD : w627752 F ≤ J / w126701 Γ b) (hi : i ≤ 1000)
    (hw : ∀ l, ∀ z ∈ Z (w l), l z ≤ 1) (hu : ∀ v, ∀ z ∈ Z (u v), v z ≤ Real.exp (J / w126701 Γ b)) :
    w136331 β u w < J / b := by
  classical
  have hG := hΓ.1
  let L : Set F := insert 0 (W ∪ (⋃ f, Z f) ∪ Set.range β)
  have hL : L.encard ≤ (Γ^[i + 4] b : ℕ) :=
    hG.v015612 0 (hG.v685523 (hG.v685523 (hG.w535839 hW (by omega))
      (hG.w557650 hφ hcard)) (hG.w535839 (hG.w789448 hφ β) (by omega)))
  have : Finite L := (Set.finite_of_encard_le_coe hL).to_subtype
  have w617538 : Nat.card L ≤ Γ^[i + 4] b := by
    rw [Nat.card_coe_set_eq]
    exact (Set.encard_le_coe_iff_finite_ncard_le.1 hL).2
  have w144036 : ∀ z ∈ W, z ∈ L := fun z hz => by simp [L, hz]
  have w533373 : ∀ f, ∀ z ∈ Z f, z ∈ L := fun f z hz => by
    simp only [L, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion]
    exact Or.inr (Or.inl (Or.inr ⟨f, hz⟩))
  have w859765 : ∀ f, β f ∈ L := fun f => by simp [L]
  have hreach : (w211514 L).v105761
      (MvPolynomial.aeval (Subtype.val : L → F) : MvPolynomial L ℤ →ₐ[ℤ] F).toRingHom W :=
    fun z hz => ⟨MvPolynomial.X ⟨z, w144036 z hz⟩, w696973 _, by simp⟩
  obtain ⟨Z₀, β₀, w253123, w826459, w796781, w761064, w694793⟩ := hlift (MvPolynomial L ℤ) (w211514 L) _ hreach
  have hmem : ∀ f, ∀ r ∈ Z₀ f, MvPolynomial.aeval (Subtype.val : L → F) r ∈ Z f := fun f r hr => by
    rw [← w253123 f]
    exact Set.mem_image_of_mem _ hr
  have w632629 : (0 : ℝ) ≤ J := by linarith
  have w723954 : Γ^[i + 7] b ≤ w126701 Γ b := hG.w033403 (le_trans (by omega : i + 7 ≤ 1007) (by norm_num)) le_rfl
  have hpos : (0 : ℝ) < (Γ^[i + 7] b : ℕ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.one_pos hG.v207317)
  have w157548 : J / (w126701 Γ b : ℕ) ≤ J / (Γ^[i + 7] b : ℕ) :=
    div_le_div_of_nonneg_left w632629 hpos (Nat.cast_le.2 w723954)
  have key := w843178 (i := i + 4) hΓ (x := (Subtype.val : L → F)) (Z := Z₀) (β := β₀)
    (hG.up hd (by omega)) w513829 w617538 (hG.up hφ (by omega)) ⟨⟨0, Set.mem_insert _ _⟩, rfl⟩
    (fun f r hr => ⟨hG.up (w796781 f r hr) (by omega), ⟨⟨_, w533373 f _ (hmem f r hr)⟩, rfl⟩,
      hG.up (w512847 f _ (hmem f r hr)) (by omega)⟩)
    (fun f => by
      have e : MvPolynomial.aeval (Subtype.val : L → F) (β₀ f) = β f := w826459 f
      rw [e]
      exact ⟨hG.up (w761064 f) (by omega), ⟨⟨β f, w859765 f⟩, rfl⟩, hG.up (hβ f) (by omega), hβ₀ f⟩)
    ((w694793 _ (Ideal.Quotient.mk _) ((w037724 _ _).mono (hG.w324033 (by omega) le_rfl))).mono
      (hG.w324033 (by omega) le_rfl))
    u w (hD.trans w157548) (fun l r hr => hw l _ (hmem _ r hr))
    fun v r hr => (hu v _ (hmem _ r hr)).trans (Real.exp_le_exp.2 w157548)
  have e : (fun f => MvPolynomial.aeval (Subtype.val : L → F) (β₀ f)) = β := funext w826459
  rw [e] at key
  exact key.trans_le (div_le_div_of_nonneg_left w632629 (Nat.cast_pos.2 hb) (Nat.cast_le.2 (hG.w016201 _ b)))

end w439130.w250134
