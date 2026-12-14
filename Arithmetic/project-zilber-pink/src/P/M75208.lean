module
public import P.M97562

@[expose] public section

namespace w439130.w611278.v276569

private lemma w669478 {a b : WithBot ℕ∞} {d : ℕ} (ha : a + 1 = d)
    (hb : b + 2 ≤ d) : ¬ a ≤ b := by
  intro hab
  have h : (d : WithBot ℕ∞) ≤ b + 1 := by
    rw [← ha]
    gcongr
  induction b using WithBot.recBotCoe with
  | bot => simp at h
  | coe b =>
    induction b using ENat.recTopCoe with
    | top => norm_cast at hb
    | coe n =>
      rw [← WithBot.coe_ofNat, ← WithBot.coe_add] at hb
      have hb' : ((n + 2 : ℕ) : WithBot ℕ∞) ≤ d := by exact_mod_cast hb
      norm_cast at h hb'
      omega

theorem w270128 : w855300 := by
  intro hA hK k S R _ _ _ _ _ _ _ _ I hinj hI hdim Q hQ hle
  obtain ⟨d, hdR, w877999⟩ := hA k R
  have w317364 : ringKrullDim S = d := (hK S R hinj inferInstance).symm.trans hdR
  by_contra hlt
  have w338072 : Q ≠ ⊥ := by
    obtain ⟨x, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    intro w307765
    apply hx0
    apply hinj
    rw [map_zero, ← Ideal.mem_bot, ← w307765]
    exact hle (Ideal.mem_map_of_mem _ hxI)
  have w146387 : Q.height = 1 := by
    have h0 : Q.height ≠ 0 := fun h => w338072 (Ideal.height_eq_zero_iff_eq_bot.mp h)
    have h2 : Q.height < 2 := not_le.mp hlt
    generalize Q.height = h at h0 h2 ⊢
    induction h using ENat.recTopCoe with
    | top => simp at h2
    | coe n =>
      norm_cast at h0 h2 ⊢
      omega
  have w582426 := w877999 Q hQ w146387
  set q := Q.comap (algebraMap S R)
  have hIq : I ≤ q := Ideal.map_le_iff_le_comap.mp hle
  have w641307 : ringKrullDim (S ⧸ q) = ringKrullDim (R ⧸ Q) :=
    (hK (S ⧸ q) (R ⧸ Q) Ideal.algebraMap_quotient_injective inferInstance).symm
  have w549460 : ringKrullDim (S ⧸ q) ≤ ringKrullDim (S ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIq) (Ideal.Quotient.factor_surjective hIq)
  exact w669478 w582426 (w317364 ▸ hdim) (w641307 ▸ w549460)

end w439130.w611278.v276569
