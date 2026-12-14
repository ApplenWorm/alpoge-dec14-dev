module
public import P.M67838

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w997786

theorem w231645 (a : ℕ) : w353121 a 0 = 1 := by simp [w353121]

theorem w441069 (a k : ℕ) : w353121 a (k + 1) = 1000 * (a + 1) * w353121 a k := by
  simp only [w353121, pow_succ']

theorem w859535 (a k : ℕ) : 1 ≤ w353121 a k := Nat.one_le_pow _ _ (by omega)

theorem w216371 (a k : ℕ) : 0 < w353121 a k := w859535 a k

theorem w220571 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : w353121 a k ≤ w353121 a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem w915304 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : w353121 a k ≤ w353121 a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem w874242 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : w353121 a k ≤ w353121 a' k' :=
  (w915304 k ha).trans (w220571 a' hk)

theorem w609903 (a j k : ℕ) : w353121 a (j + k) = w353121 a j * w353121 a k := pow_add _ _ _

theorem w904306 (a k : ℕ) : k ≤ w353121 a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem w974999 {a k : ℕ} (hk : 1 ≤ k) : a ≤ w353121 a k := by
  have h1 : a ≤ w353121 a 1 := by simp only [w353121, pow_one]; omega
  exact h1.trans (w220571 a hk)

theorem w418161 (a j k : ℕ) : w353121 a j + w353121 a k ≤ w353121 a (max j k + 1) := by
  have hj := w220571 a (le_max_left j k)
  have hk := w220571 a (le_max_right j k)
  rw [w441069]
  have : 2 * w353121 a (max j k) ≤ 1000 * (a + 1) * w353121 a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem w666759 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem w366709 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

open MvPolynomial

section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}

theorem w587752 (hX : 1 ≤ X) (w477127 : X ≤ X') (hL : L ≤ L') (h : v686540 X L y f) : v686540 X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (w666759 hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left w477127 _).trans (Nat.pow_le_pow_right (hX.trans w477127) (w666759 hL))

theorem w290893 (hX : 1 ≤ X) : v686540 X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (w366709 L)
  · classical
    simp [w439130.w966260.w930355.w526300, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX

theorem w891519 (hX : 2 ≤ X) : v686540 X L y (1 : K) := by
  classical
  have w713276 : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (w366709 L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc w439130.w966260.w930355.w526300 (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair w713276]
          simp [coeff_X, coeff_one, w713276, w713276.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := w366709 L; omega) X
end Sized

variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}

theorem w972953 (hX : 1 ≤ X) : 𝒢.w799124 X L 0 := ⟨𝒢.z.A.zero_mem, w290893 hX⟩

theorem w487452 (hX : 2 ≤ X) : 𝒢.w799124 X L 1 := ⟨𝒢.z.A.one_mem, w891519 hX⟩

theorem w781718 (hX : 1 ≤ X) (w477127 : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.w799124 X L f) : 𝒢.w799124 X' L' f :=
  ⟨h.1, w587752 hX w477127 hL h.2⟩

theorem w698232 (hX : 1 ≤ X) (w477127 : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.v810589 X L v) : 𝒢.v810589 X' L' v :=
  ⟨h.1, fun b i => w781718 hX w477127 hL (h.2 b i)⟩

theorem w736362 {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.v810589 X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.v810589 X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩

theorem v339674 (hX : 1 ≤ X) (ha : a ≤ a') (w477127 : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.v502187 a X L f) : 𝒢.v502187 a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨w781718 hX w477127 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem w208898 {𝒢 : Germ ℚ} (hX : 1 ≤ X) (w477127 : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.v752461 a X L J f) : 𝒢.v752461 a X' L' J f :=
  ⟨v339674 hX le_rfl w477127 hL h.1, h.2⟩

theorem w511967 {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (w513829 : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.v752461 a X L J f) : 𝒢.v752461 a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) w513829)⟩

section Laws
variable [CharZero F]

theorem w181630 (hR : w311652) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]

theorem v109255 (hR : w311652) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (w181630 hR 𝒢 _ fun i => by simp [h i])

theorem w215690 (hR : w311652) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  w181630 hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp

theorem w927026 (hR : w311652) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.w799124 X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i

theorem w836189 (hR : w311652) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.v810589 X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws

end w439130.V.w121505.w997786
