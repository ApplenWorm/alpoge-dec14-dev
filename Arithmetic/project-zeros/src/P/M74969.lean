module

public import P.M97925

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w279984

open w920300 w920300.v493898

theorem w554624 (n g : ℕ) :
    Fintype.card (w568353 n g) = (w740294 n (v153280 n) (2 ^ g) (64 * n)).card :=
  Fintype.card_coe _

theorem w086264 (n g : ℕ) :
    Fintype.card (w518888 n g) = (Finset.univ \ w740294 n (v153280 n) (2 ^ g) (64 * n)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

theorem w197735 (n g : ℕ) :
    Fintype.card (w568353 n g) + Fintype.card (w518888 n g) = (v153280 n + 1) * 2 ^ g := by
  rw [w554624, w086264, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem w763740 (N n M g : ℕ) : w924283 N n M g = N * n * M * Fintype.card (w568353 n g) := by
  simp only [w924283, Fintype.card_prod, Fintype.card_fin]
  ring

theorem w617921 (N n M g : ℕ) : w178955 N n M g = N * n * M * Fintype.card (w518888 n g) := by
  simp only [w178955, Fintype.card_prod, Fintype.card_fin]
  ring

theorem w332585 (N n M g : ℕ) :
    w924283 N n M g + w178955 N n M g = N * n * M * ((v153280 n + 1) * 2 ^ g) := by
  rw [w763740, w617921, ← w197735, mul_add]

theorem w393927 (N n M : ℕ) {g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : w178955 N n M g ≤ 60 * w924283 N n M g := by
  have hD : 2 ^ 10 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h := w220210 (k := n) (r := v153280 n) hn rfl hD
  rw [w617921, w763740, w086264, w554624]
  calc N * n * M * (Finset.univ \ w740294 n (v153280 n) (2 ^ g) (64 * n)).card
      ≤ N * n * M * (60 * (w740294 n (v153280 n) (2 ^ g) (64 * n)).card) := Nat.mul_le_mul_left _ h
    _ = 60 * (N * n * M * (w740294 n (v153280 n) (2 ^ g) (64 * n)).card) := by ring

theorem w279367 {n g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : 1 ≤ Fintype.card (w568353 n g) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 10 := ⟨g - 10, by omega⟩
  have hlt : 352 * 2 ^ m < 2 ^ (m + 10) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    have := Nat.one_le_two_pow (n := m)
    omega
  refine Fintype.card_pos_iff.mpr ⟨⟨((0 : Fin (v153280 n + 1)), ⟨352 * 2 ^ m, hlt⟩), ?_⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnm : (n : ℝ) ≤ 2 ^ m * n := le_mul_of_one_le_left (by positivity) hP1
  have w462571 : (((2 ^ (m + 10) : ℕ) : ℝ)) = 2 ^ m * 1024 := by push_cast; rw [pow_add]; norm_num
  simp only [w740294, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, mul_zero, zero_le,
    w462571]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem w578409 {N n M g : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 10 ≤ g) :
    1 ≤ w924283 N n M g := by
  rw [w763740]
  have h := w279367 hn hg
  have h1 : 1 ≤ N * n * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem w293350 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η : ℝ}
    (w054873 : ∀ t, w699599 β₀ η n (f t)) (t : Fin (w924283 N n M g)) :
    w699599 β₀ η n (w606557 (n := n) (M := M) f g t) := by
  obtain ⟨h1, h2⟩ := w054873 ((Fintype.equivFin _).symm t).1.1
  refine ⟨fun k => ?_, fun k hk => h2 k ?_⟩
  · exact le_trans (Nat.sub_le _ _) (h1 k)
  · intro h0
    apply hk
    simp only [w606557, h0, Nat.zero_sub]

theorem w863963 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ}
    (w054873 : ∀ t, w699599 β₀ η n (f t)) (w183792 : β₀ ≤ 1 / 100) (hη : 0 < η) (w282593 : η ≤ 1 / (2 : ℝ) ^ g)
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (t : Fin (w178955 N n M g)) (b : Bool) :
    w699599 β₀ η n (w747806 (n := n) (M := M) f g η x t b) := by
  have hD : 0 < 2 ^ g := by positivity
  have w313153 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact w282593
  have w999132 : n ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    exact_mod_cast hnx.trans this
  exact (w488640 (k := n) (h := 1) f w054873 w183792 one_pos hη (r := v153280 n) rfl hn
    ((Fintype.equivFin _).symm t).1 _ hD w313153 2 ⌈x⌉₊ w999132).2 _

theorem w324806 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (k : ℤ) :
    ∑ β : Fin (N * n * M), ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℝ) =
      ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.prodAssoc _ _ _))) _ _
    (fun _ => rfl)

theorem w632695 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η c₁ : ℝ} (w054873 : ∀ t, w699599 β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁)
    (hf : c₁ * n ≤ w428658 β₀ η f) :
    ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      η * ∑ β : Fin N × Fin n × Fin M, ∑ k ∈ Finset.Ico 0 (w519940 β₀ η), ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h := w176634 (k := n) f w054873 hβ₀ hη hN hM hn hc₁ hf
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  unfold w428658 at h
  simp only [w324806] at h
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm] at h
  linarith

theorem w490679 {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (k : ℤ) :
    ∑ t : Fin (w924283 N n M g), ((w606557 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      Fintype.card (w568353 n g) * ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h1 : ∑ t : Fin (w924283 N n M g), ((w606557 (n := n) (M := M) f g t k : ℕ) : ℝ) =
      ∑ x : (Fin N × Fin n × Fin M) × w568353 n g, ((f x.1.1 k - x.1.2.1 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Fintype.equivFin ((Fin N × Fin n × Fin M) × w568353 n g)).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem w310431 {N n M : ℕ} (f : Fin N → ℤ → ℕ) {g : ℕ} {β₀ η c₁ : ℝ}
    (w054873 : ∀ t, w699599 β₀ η n (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hg : 10 ≤ g) (hc₁ : 0 ≤ c₁) (hf : c₁ * n ≤ w428658 β₀ η f) :
    c₁ ^ 2 * n / (4 * β₀) ≤ w428658 β₀ η (w606557 (n := n) (M := M) f g) := by
  have h := w632695 f w054873 hβ₀ hη hN hn hM hc₁ hf
  have hK : (0 : ℝ) < Fintype.card (w568353 n g) := by exact_mod_cast w279367 hn hg
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  have hcol : ((w924283 N n M g : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * Fintype.card (w568353 n g) := by
    rw [w763740]; push_cast; ring
  unfold w428658
  simp only [w490679, hcol]
  have e : ∀ k : ℤ, ((Fintype.card (w568353 n g) : ℝ) * ∑ β : Fin N × Fin n × Fin M,
        ((f β.1 k - β.2.1 : ℕ) : ℝ)) / (((N * n * M : ℕ) : ℝ) * Fintype.card (w568353 n g)) =
      (∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ)) / ((N * n * M : ℕ) : ℝ) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm]
  linarith

end w920300.v493898.w279984
