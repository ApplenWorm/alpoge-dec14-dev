import P.M00775

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private def w734060 (r m : ℕ) :
    ({v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}ᶜ : Set (v973332 (w158898 r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [w158898] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [w158898]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, w573381⟩ := v
    have h₂ : j ≠ 0 := w573381
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem w053356 (r m : ℕ) :
    ({v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}ᶜ : Set (v973332 (w158898 r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (w734060 r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem w430109 (r m : ℕ) : v696127 {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0} := by
  intro v w573381 u _ hu
  simp only [Set.mem_ofPred_eq] at w573381 ⊢
  omega

private theorem w961190 {r m : ℕ} {S : Set (v973332 (w158898 r (m + 1)))} (hS : v696127 S) {y : v973332 (w158898 r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : v696127 (S \ {y}) := by
  intro v w573381 u hu₁ hu₂
  refine ⟨hS v w573381.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨w573381.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact w573381.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem w399198 (w551031 : w491570) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : v129527 K (w158898 r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ w271546 p _ K 1 γ) (hδ : 0 < δ)
    (w646079 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (v973332 (w158898 r (m + 1)))) (c : ℝ), v696127 S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → w472901 (w652669 p c Q) S →
      w472901 (w652669 p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ w982016
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using w982016
  | succ n ih =>
    intro S c hS hsub hn hc w982016
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have w713276 : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr w713276)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have w098429 : ∀ v ∈ S \ {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v w573381 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr w573381)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have w424931 := w551031 p K r m S y Q c γ δ e hS hy0 hγ hδ w646079 he hpk w982016
    have w560680 := Set.ncard_add_ncard_compl S
    have w438102 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have w871604 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (w961190 hS hy0 w098429)
      (fun v w573381 => ⟨hsub w573381, by rintro rfl; exact hy0 w573381⟩) hn' (by omega) w424931
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem w820782 : w138035 := by
  intro w462571 w551031 p _ K _ _ _ r m Q γ δ e hQ hγ hδ w646079 he hp
  have hstart : w472901 (w652669 p 0 Q) (Set.univ : Set (v973332 (w158898 r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [v957260], by rw [w379477]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have w982016 := w399198 w551031 p K r m Q γ δ e hγ hδ w646079 he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, w053356]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, w795580⟩ :=
    w462571 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (w430109 r m) hγ hδ w646079 he w982016
  rw [w053356] at w795580
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, w795580⟩

end w439130.w846084
