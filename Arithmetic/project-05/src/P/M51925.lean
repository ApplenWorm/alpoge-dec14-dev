module

public import P.M16860
public import P.M52888
public import P.M99787

@[expose] public section

namespace w387988.w206840

open w351061 w439130.V.w618655

private theorem w211533 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R}
    (h : w536890 e t) (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, hz⟩

open scoped Classical in
theorem w156582 : w079183 := by
  intro G G' hL w728137 w725415 g F _ _ τ p hF hp hp0 hph z hsq
  have hG := hL.1
  have hB : G (g + 4) ≤ G^[5] g := hG.v073861 (hG.w877084 4 g)
  have hgB : g + 4 ≤ G (g + 4) := (Nat.le_add_right _ 2).trans (hG.w188650 _)
  have w306891 : 16 ≤ G^[5] g :=
    hG.up ((by norm_num : 16 ≤ 1000).trans (hG.w397981 g)) (by norm_num)
  have w471838 : 16 * G (g + 4) ≤ G' g := hL.le (hG.v904578 w306891 hB) (by norm_num)
  have w939040 : (g : ℝ) ≤ ((g + 4 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right g 4
  have w760305 := w552640 F τ
  have hτ : Function.Injective fun i => τ (p i) := τ.injective.comp hp
  by_cases hz : ∃ i, z = p i
  ·
    obtain ⟨i, rfl⟩ := hz
    right
    have : (g : ℝ) ≤ G' g := by exact_mod_cast (by omega : g ≤ 16 * G (g + 4)).trans w471838
    exact (hph i).trans this
  push Not at hz
  have w042980 : z ∉ Finset.univ.image p := by simpa [eq_comm] using hz
  have w445545 : τ z ∉ Finset.univ.image fun i => τ (p i) := by
    simpa [τ.injective.eq_iff, eq_comm] using hz
  have hcard : (Finset.univ.image p).card = 4 := by
    rw [Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  have w346044 : (Finset.univ.image fun i => τ (p i)).card = 4 := by
    rw [Finset.card_image_of_injective _ hτ, Finset.card_univ, Fintype.card_fin]
  have w689457 := w728137 (g + 4) F (Finset.univ.image p) (Finset.univ.image fun i => τ (p i))
    (hF.mono (Nat.le_add_right g 4)) (Finset.univ_nonempty.image _)
    (Finset.univ_nonempty.image _) (by simpa using hp0)
    (by simpa using hp0) (by omega) (by omega)
    (by simpa using fun i => (hph i).trans w939040)
    (by simpa [w760305] using fun i => (hph i).trans w939040) z w042980 (τ z) w445545
  rcases w689457 with hex | w689457
  · exact Or.inl (w211533 hex (by omega))
  right
  have w833455 := w725415 (g + 4) F 4 p (fun i => τ (p i)) (by norm_num) (by omega) hp hτ
    (fun i => (hph i).trans w939040) (fun i => by rw [w760305]; exact (hph i).trans w939040) z (τ z) hz
    (fun i h => hz i (τ.injective h)) (fun i => by simpa only [map_sub] using hsq i)
  simp only [← map_sub, w760305] at w833455
  rw [hcard, w346044, w760305] at w689457
  have hdiff : ∑ i, w351061.ht (z - p i) ≤ ∑ i : Fin 4, (ht z + g + Real.log 2) :=
    Finset.sum_le_sum fun i _ => (w387988.w727055 z (p i)).trans (by linarith [hph i])
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hdiff
  set ε : ℝ := 1 / (((g + 4 : ℕ) : ℝ) + 1) with hε
  have w992630 : ε ≤ 1 / 5 := by
    rw [hε]
    gcongr
    push_cast
    linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hh := w387988.w552000 z
  have w301124 : ε * ht z ≤ 1 / 5 * ht z := mul_le_mul_of_nonneg_right w992630 hh
  have w885552 : (g : ℝ) + 4 ≤ G (g + 4) := by exact_mod_cast hgB
  have hfin : (16 * G (g + 4) : ℝ) ≤ G' g := by exact_mod_cast w471838
  have w463900 := Real.log_two_lt_d9
  push_cast at w689457 w833455 hfin
  linarith

end w387988.w206840
