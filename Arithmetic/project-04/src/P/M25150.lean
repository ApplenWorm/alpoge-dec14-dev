module
public import P.M39924
import P.M56068
import P.M90777
import P.M37465

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem w249146 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p m : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (w911673 : ¬ l ∣ 6 * p) (hm : ¬ l ∣ m) :
    w698702 w (6 * p * m : L) = 0 := by
  have h : ¬ l ∣ 6 * p * m := fun h => (hl.dvd_mul.mp h).elim w911673 hm
  have := w824763 hl hw h
  push_cast at this
  exact this

theorem w972866 {L : Type} [Field L] [NumberField L] {w : HeightOneSpectrum (𝓞 L)}
    {l p : ℕ} (hl : l.Prime) (hw : w.valuation L (l : L) < 1) (w911673 : ¬ l ∣ 6 * p) :
    w698702 w (6 * p : L) = 0 := by
  have := w824763 hl hw w911673
  push_cast at this
  exact this

theorem w981178 (hIM : w813638) (w536993 : w227687) {F : Type}
    [Field F] [NumberField F] {W : WeierstrassCurve F} {p d : ℕ} [Fact p.Prime] {L : Type} [Field L]
    [NumberField L] (f : Frame W p L) (hW : w146552 W p) (hd : finrank ℚ F ≤ d)
    (hp : 10 ^ 40 ≤ p) (Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M : (F →+* L) → (F →+* L) → ℕ)
    (hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ w081896 ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), w698702 w (6 * p * M a b : L) = 0 →
        0 ≤ w698702 w (a (w420111 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0)
    (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F ∧ ¬ l ∣ 6 * p ∧
      (∀ a b, a ≠ b → ¬ l ∣ M a b) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal → v.valuation F (w420111 W) ≤ 1) :
    ∑ l ∈ P, log l ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (w420111 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) := by
  classical
  have : IsGalois ℚ L := f.w196243
  have w713276 : Nonempty (F →+* L) := f.embeds
  have : Finite (F →+* L) := w431534 (L := L) F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  obtain ⟨T, r, hT, hsum⟩ := w581009 (L := L) P (fun l hl => (hP l hl).1)
  set C : ℝ := 16 * 10 ^ 30 * d ^ 2 * (2 * ht (w420111 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)
  have w774704 : 0 ≤ ht (w420111 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have w800614 : 0 ≤ log (p : ℝ) :=
    log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have w819175 : 0 ≤ C := by positivity
  have w445726 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have w036682 : ∀ w, ∃ k : (F →+* L) × (F →+* L) × Matrix (Fin 2) (Fin 2) (ZMod p), w ∈ T →
      k.1 ≠ k.2.1 ∧ k.2.2 ∈ Ψ k.1 k.2.1 ∧ ∃ s : L ≃ₐ[ℚ] L,
        (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) ∧ (s : L →+* L).comp k.1 = k.2.1 ∧
          ((f.S s k.1).adjugate * k.2.2).trace = 0 := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨w518737, hrw⟩ := hT w hw
      obtain ⟨hl, hdisc, w203021, w104236, w937357⟩ := hP _ w518737
      obtain ⟨s, a, hs, w399197⟩ := hIM F L (r w) w w713276 hl hdisc hrw
      have hab : a ≠ (s : L →+* L).comp a := fun h => w399197 h.symm
      obtain ⟨ψ, hψ, w592256⟩ := (hΨ a _ hab).2.2 w s
        (w249146 hl hrw w203021 (w104236 _ _ hab)) (w274390 a hrw w937357) hs rfl
      exact ⟨(a, (s : L →+* L).comp a, ψ), fun _ => ⟨hab, hψ, s, hs, rfl, w592256⟩⟩
    · obtain ⟨a⟩ := w713276
      exact ⟨(a, a, 0), fun h => absurd h hw⟩
  choose κ hκ using w036682
  have w423081 : ∀ k ∈ T.image κ, (∑ w ∈ T with κ w = k,
      (w698702 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ C := by
    intro k hk
    obtain ⟨w₀, hw₀, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hab, hψ, -⟩ := hκ w₀ hw₀
    obtain ⟨w557112, w562577⟩ := (hΨ _ _ hab).2.1 _ hψ
    refine w605116 w536993 f hW hd hp hab w557112 w562577 _ r ?_
    intro w hw
    obtain ⟨w738511, w368782⟩ := Finset.mem_filter.mp hw
    obtain ⟨w518737, hrw⟩ := hT w w738511
    obtain ⟨hl, -, w203021, -, w937357⟩ := hP _ w518737
    have hw' := hκ w w738511
    rw [w368782] at hw'
    obtain ⟨-, -, s, hs, hsab, w592256⟩ := hw'
    exact ⟨hl, hrw, w972866 hl hrw w203021, w274390 _ hrw w937357, s, hs, hsab, w592256⟩
  have w601450 : ((T.image κ).card : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) := by
    set U := (Finset.univ : Finset ((F →+* L) × (F →+* L))).filter (fun w085426 => w085426.1 ≠ w085426.2)
    have hsub : T.image κ ⊆ U.biUnion (fun w085426 => (Ψ w085426.1 w085426.2).image (fun ψ => (w085426.1, w085426.2, ψ))) := by
      intro k hk
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hab, hψ, -⟩ := hκ w hw
      rw [Finset.mem_biUnion]
      exact ⟨((κ w).1, (κ w).2.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        Finset.mem_image.mpr ⟨_, hψ, rfl⟩⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul U _ (6 * d ^ 2 + 2)
      (fun w085426 hab => Finset.card_image_le.trans (hΨ _ _ (Finset.mem_filter.mp hab).2).1))
    have hhom : Fintype.card (F →+* L) ≤ finrank ℚ F := by
      rw [← Nat.card_eq_fintype_card]
      exact w067269 (L := L) F
    have hU : U.card ≤ finrank ℚ F ^ 2 := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, Fintype.card_prod, sq]
      exact Nat.mul_le_mul hhom hhom
    have h2 : (T.image κ).card ≤ finrank ℚ F ^ 2 * (6 * d ^ 2 + 2) :=
      h1.trans (Nat.mul_le_mul_right _ hU)
    exact_mod_cast h2
  have w137697 : ∑ l ∈ P, log (l : ℝ) =
      (∑ w ∈ T, (w698702 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
    rw [hsum, mul_div_cancel_left₀ _ w445726.ne']
  rw [w137697, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := T.image κ)
    (fun w hw => Finset.mem_image_of_mem κ hw), Finset.sum_div]
  calc _ ≤ ∑ k ∈ T.image κ, C := Finset.sum_le_sum w423081
    _ = (T.image κ).card * C := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right w601450 w819175

end w387988.v622112
