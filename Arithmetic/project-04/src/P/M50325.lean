module
public import P.M06731

@[expose] public section

noncomputable section

namespace w439130.w611278

def w138517 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') (D : Derivation L' K' K') (F : IntermediateField L' K') (t : K') :
    Prop :=
  ∀ y ∈ F, y ≠ 0 → t * (y⁻¹ * D y) ∈ O

def w995796 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → (l : K') ∈ O → (l : K')⁻¹ ∉ O →
    ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) → (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∀ x : K', x ≠ 0 →
      (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O

def w315463 : Prop :=
  w995796 → w441746

def w498805 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (δ l : ℕ), l.Prime →
    ∀ (F : IntermediateField L' K') (O : ValuationSubring K'),
    IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    HenselianLocalRing (O.comap (algebraMap F K')) → FiniteDimensional F K' →
    Module.finrank F K' ≤ δ → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    ∃ (N : Type) (_ : Field N) (_ : Algebra L' N) (_ : Algebra K' N)
      (_ : IsScalarTower L' K' N) (w905981 : ValuationSubring N) (w112108 : Derivation L' N N)
      (T : IntermediateField L' N) (k : ℕ) (M : ℕ → IntermediateField L' N),
      w905981.comap (algebraMap K' N) = O ∧
      (∀ z : K', w112108 (algebraMap K' N z) = algebraMap K' N (D z)) ∧
      F.map (IsScalarTower.toAlgHom L' K' N) ≤ T ∧
      ¬ l ∣ IntermediateField.relfinrank (F.map (IsScalarTower.toAlgHom L' K' N)) T ∧
      M 0 = T ∧
      (∀ i < k, M i ≤ M (i + 1) ∧ IntermediateField.relfinrank (M i) (M (i + 1)) = l) ∧
      M k = ⊤ ∧ k ≤ padicValNat l δ.factorial ∧
      (∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        ∀ y ∈ E, w112108 y ∈ E) ∧
      ∀ E : IntermediateField L' N, F.map (IsScalarTower.toAlgHom L' K' N) ≤ E →
        IsDiscreteValuationRing (w905981.comap (algebraMap E N)) ∧
          HenselianLocalRing (w905981.comap (algebraMap E N))

def w929475 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    w138517 O D F ((l : K) ^ c) → w138517 O D M ((l : K) ^ c)

def w269133 : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    w138517 O D F ((l : K) ^ c) → w138517 O D M ((l : K) ^ (c + 1))

def w684190 : Prop :=
  w315463 → w498805 →
    w929475 → w269133 → w441746

private theorem w614534
    (hT : w498805) (hm : w929475)
    (hw : w269133) : w995796 := by
  intro L' K' _ _ _ _ δ l hl F O w257657 w476806 hfin hδ w924802 w724715 D hDF w463900 x hx
  obtain ⟨N, _, _, _, _, w905981, w112108, T, k, M, w041700, hDN, w601808, w568991, w646646, w472785, hMk, hk, hDE, hE⟩ :=
    hT L' K' δ l hl F O w257657 w476806 hfin hδ D hDF
  have hmem : ∀ z : K', algebraMap K' N z ∈ w905981 ↔ z ∈ O := by
    intro z; rw [← w041700]; exact Iff.rfl
  have hcast : algebraMap K' N (l : K') = (l : N) := map_natCast _ _
  have w160814 : (l : N) ∈ w905981 := hcast ▸ (hmem _).2 w924802
  have w888850 : (l : N)⁻¹ ∉ w905981 := by
    rw [← hcast, ← map_inv₀, hmem]; exact w724715
  have hbase : w138517 w905981 w112108 (F.map (IsScalarTower.toAlgHom L' K' N)) ((l : N) ^ 0) := by
    intro y hy hy0
    obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
    rw [IsScalarTower.toAlgHom_apply] at hy0 ⊢
    have w333658 : z ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [pow_zero, one_mul, hDN, ← map_inv₀, ← map_mul, hmem]
    exact w463900 z hz w333658
  have hF := hE _ le_rfl
  have w123776 := hm L' N l 0 hl _ T w905981 w601808 hF.1 hF.2 w568991 w160814 w888850 w112108 (hDE _ le_rfl) (hDE T w601808)
    hbase
  have hchain : ∀ i, i ≤ k → F.map (IsScalarTower.toAlgHom L' K' N) ≤ M i ∧
      w138517 w905981 w112108 (M i) ((l : N) ^ i) := by
    intro i
    induction i with
    | zero => intro _; rw [w646646]; exact ⟨w601808, w123776⟩
    | succ i ih =>
      intro hi
      obtain ⟨hle, w700477⟩ := ih (by omega)
      obtain ⟨w432643, hrank⟩ := w472785 i (by omega)
      have w483325 := hE _ hle
      exact ⟨hle.trans w432643, hw L' N l i hl (M i) (M (i + 1)) w905981 w432643 w483325.1 w483325.2 hrank w160814 w888850
        w112108 (hDE _ hle) (hDE _ (hle.trans w432643)) w700477⟩
  have hx' : algebraMap K' N x ≠ 0 := (map_ne_zero _).2 hx
  have htop := (hchain k le_rfl).2 (algebraMap K' N x) (by rw [hMk]; trivial) hx'
  rw [hDN, ← map_inv₀, ← map_mul, ← hcast, ← map_pow, ← map_mul, hmem] at htop
  have w029414 : k ≤ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) := by
    split_ifs with h
    · have h0 : padicValNat l δ.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd fun hd => by
          have := (Nat.Prime.dvd_factorial hl).1 hd; omega
      omega
    · omega
  rw [← Nat.sub_add_cancel w029414, pow_add, mul_assoc]
  exact O.mul_mem _ _ (O.pow_mem w924802 _) htop

theorem w792219 : w684190 :=
  fun w418967 hT hm hw => w418967 (w614534 hT hm hw)

def w458372 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (w905981 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (w905981.comap (algebraMap F N)) →
    HenselianLocalRing (w905981.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E →
      IsDiscreteValuationRing (w905981.comap (algebraMap E N)) ∧
        HenselianLocalRing (w905981.comap (algebraMap E N))

def w085837 : Prop :=
  w458372 → w498805

def w646008 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (K₁ : Type) (_ : Field K₁) (_ : Algebra L' K₁) (_ : Algebra K' K₁)
      (_ : IsScalarTower L' K' K₁) (O₁ : ValuationSubring K₁) (D₁ : Derivation L' K₁ K₁)
      (F₁ : IntermediateField L' K₁),
      O₁.comap (algebraMap K' K₁) = O ∧
      (∀ z : K', D₁ (algebraMap K' K₁ z) = algebraMap K' K₁ (D z)) ∧
      IsDiscreteValuationRing (O₁.comap (algebraMap F₁ K₁)) ∧
      HenselianLocalRing (O₁.comap (algebraMap F₁ K₁)) ∧ FiniteDimensional F₁ K₁ ∧
      Module.finrank F₁ K₁ ≤ Module.finrank F K' ∧ (∀ y ∈ F₁, D₁ y ∈ F₁) ∧
      ∀ y ∈ F₁, y ≠ 0 → y⁻¹ * D₁ y ∈ O₁

def w327422 : Prop :=
  w646008 → w315463

def w342413 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (w905981 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (w905981.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → IsDiscreteValuationRing (w905981.comap (algebraMap E N))

def w334898 : Prop :=
  ∀ (L' N : Type) [Field L'] [Field N] [Algebra L' N] [CharZero L'] (F : IntermediateField L' N)
    (w905981 : ValuationSubring N), FiniteDimensional F N →
    IsDiscreteValuationRing (w905981.comap (algebraMap F N)) →
    HenselianLocalRing (w905981.comap (algebraMap F N)) →
    ∀ E : IntermediateField L' N, F ≤ E → HenselianLocalRing (w905981.comap (algebraMap E N))

theorem w096025 (hD : w342413)
    (hH : w334898) : w458372 :=
  fun L' N _ _ _ _ F w905981 hfin w257657 w476806 E hE =>
    ⟨hD L' N F w905981 hfin w257657 E hE, hH L' N F w905981 hfin w257657 w476806 E hE⟩

def w254701 : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω], Algebra.IsAlgebraic F Ω →
    ∀ W₁ W₂ : ValuationSubring Ω, HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
      W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) → W₁ = W₂

def w112931 : Prop :=
  w254701 → w334898

def w607637 : Prop :=
  ∀ (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [CharZero L'] (F : IntermediateField L' K')
    (O : ValuationSubring K'), IsDiscreteValuationRing (O.comap (algebraMap F K')) →
    FiniteDimensional F K' → ∀ D : Derivation L' K' K', (∀ y ∈ F, D y ∈ F) →
    (∀ y ∈ F, y ≠ 0 → y⁻¹ * D y ∈ O) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra L' M) (_ : Algebra K' M)
      (_ : IsScalarTower L' K' M) (w576432 : ValuationSubring M) (E : IntermediateField L' M)
      (w939101 : Derivation L' E E),
      w576432.comap (algebraMap K' M) = O ∧ F.map (IsScalarTower.toAlgHom L' K' M) ≤ E ∧
      (∀ (y : F) (hy : algebraMap K' M y ∈ E), ((w939101 ⟨_, hy⟩ : E) : M) = algebraMap K' M (D y)) ∧
      IsDiscreteValuationRing (w576432.comap (algebraMap E M)) ∧
      HenselianLocalRing (w576432.comap (algebraMap E M)) ∧
      ∀ y : E, y ≠ 0 → ((y⁻¹ * w939101 y : E) : M) ∈ w576432

def w214505 : Prop := w607637 → w646008

def w875205 : Prop :=
  ∀ (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] (W₁ W₂ : ValuationSubring Ω),
    HenselianLocalRing (W₁.comap (algebraMap F Ω)) →
    W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω) →
    ∀ (p : Polynomial F) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      Polynomial.aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False

def w826866 : Prop :=
  w875205 → w254701

end w439130.w611278
