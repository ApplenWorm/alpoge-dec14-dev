import P.M08384
import P.M81749
import P.M61561

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w713757 (X m N : Γ) (hm : m ≠ 0) (hN : N ≠ 0) : X / N ^ 2 / (m / N) = X / (m * N) := by
  have hmN : m / N ≠ 0 := div_ne_zero hm hN
  apply mul_right_cancel₀ (mul_ne_zero hm hN)
  rw [div_mul_cancel₀ X (mul_ne_zero hm hN)]
  rw [show m * N = m / N * N ^ 2 by rw [pow_two, ← mul_assoc, div_mul_cancel₀ m hN]]
  rw [← mul_assoc, div_mul_cancel₀ _ hmN, div_mul_cancel₀ X (pow_ne_zero 2 hN)]

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem w404426 [CharZero F] {b : Fin 4 → F} (s : w376741.w897359 D b) (side : Bool)
    (hR : w376741.w022940 D v δ (w376741.v992182 side b)) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (w242643 : v (b j) = max (v (b 2)) (v (b 3))) :
    w965545 D v b = w376741.v688224 D v b * (max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3))) := by
  have w573381 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 0)) (le_max_left _ _))
  have w304552 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 2)) (le_max_left _ _))
  have hN := w874138 v b
  have w595136 : n746359 v b ≠ 0 := by rw [hN]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hm1) (le_max_left _ _))
  have w159613 : min (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) ≠ 0 := by
    rcases min_choice (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) with h | h <;> rw [h] <;> assumption
  rw [w376741.v688224, w555394, v081207, w713757 _ _ _ w159613 w595136, hN, min_mul_max, div_mul_cancel₀ _ (mul_ne_zero hm1 w304552)]

theorem w368362 [CharZero F] {b : Fin 4 → F} (s : w376741.w897359 D b) (side : Bool)
    (hR : w376741.w022940 D v δ (w376741.v992182 side b)) {w450000 : K} {L : Γ} (hL : w376741.v688224 D v b = L)
    (hk : v (algebraMap K F w450000) = L) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (w242643 : v (b j) = max (v (b 2)) (v (b 3))) :
    v (w569121 D b w450000 i j) = 1 := by
  have w573381 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := w404426 D v δ s side hR hi hj hmi w242643
  have htop := (w508950 D v δ s side hR).1 i j hi hj hmi w242643
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 0)) (le_max_left _ _))
  have w304552 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 2)) (le_max_left _ _))
  have w076856 : w965545 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.w727026 0 1 (by decide)))) (w977880 D v b 0 1))
  have w941567 : w376741.v688224 D v b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hE; exact w076856 hE
  rw [w569121, map_div₀, map_mul, map_mul, w754044 D v b j i, htop, hE, hmi, w242643, hk, ← hL,
    mul_comm (w376741.v688224 D v b)]
  exact div_self (mul_ne_zero (mul_ne_zero hm1 w304552) w941567)


theorem w215341 [CharZero F] {b : Fin 4 → F} (s : w376741.w897359 D b) (side : Bool)
    (hR : w376741.w022940 D v δ (w376741.v992182 side b)) {w450000 : K} {L : Γ} (hL : w376741.v688224 D v b = L)
    (hk : v (algebraMap K F w450000) = L) {i j i' j' : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (hi' : i' = 0 ∨ i' = 1) (hj' : j' = 2 ∨ j' = 3)
    (hmi : v (b i) = max (v (b 0)) (v (b 1))) (w242643 : v (b j) = max (v (b 2)) (v (b 3)))
    (w356344 : v (b i') = max (v (b 0)) (v (b 1))) (w369151 : v (b j') = max (v (b 2)) (v (b 3))) :
    v (w569121 D b w450000 i j - w569121 D b w450000 i' j') < 1 := by
  have w573381 : ∀ k, v (b k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (s.ne k)
  have hE := w404426 D v δ s side hR hi hj hmi w242643
  rw [hL] at hE
  obtain ⟨-, w617143, w020316⟩ := w508950 D v δ s side hR
  have hm1 : max (v (b 0)) (v (b 1)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 0)) (le_max_left _ _))
  have w304552 : max (v (b 2)) (v (b 3)) ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 2)) (le_max_left _ _))
  have w076856 : w965545 D v b ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (s.w727026 0 1 (by decide)))) (w977880 D v b 0 1))
  have w262360 : L ≠ 0 := by intro h0; rw [h0, zero_mul] at hE; exact w076856 hE
  have w532320 : algebraMap K F w450000 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hk; exact w262360 hk.symm
  have e : w569121 D b w450000 i j - w569121 D b w450000 i' j' =
      v132842 D b i' i / (b i * b i' * algebraMap K F w450000) - v132842 D b j' j / (b j * b j' * algebraMap K F w450000) := by
    have h1 := s.ne i
    have h2 := s.ne j
    have h3 := s.ne i'
    have h4 := s.ne j'
    simp only [w569121, v132842]
    field_simp
    ring
  rw [e]
  refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_)
  · by_cases hii : i' = i
    · rw [hii]; simp [v132842]
    have hp : v (v132842 D b i' i) = v (v132842 D b 0 1) := by
      rcases hi with rfl | rfl <;> rcases hi' with rfl | rfl
      · exact absurd rfl hii
      · exact w754044 D v b 1 0
      · rfl
      · exact absurd rfl hii
    rw [map_div₀, map_mul, map_mul, hp, hmi, w356344, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero hm1 hm1) w262360))).2
    apply w946014 (a := max (v (b 2)) (v (b 3)))
    calc max (v (b 2)) (v (b 3)) * v (v132842 D b 0 1) < max (v (b 0)) (v (b 1)) * w965545 D v b := w617143
      _ = max (v (b 2)) (v (b 3)) * (max (v (b 0)) (v (b 1)) * max (v (b 0)) (v (b 1)) * L) := by
        rw [hE]; ac_rfl
  · by_cases w610183 : j' = j
    · rw [w610183]; simp [v132842]
    have hp : v (v132842 D b j' j) = v (v132842 D b 2 3) := by
      rcases hj with rfl | rfl <;> rcases hj' with rfl | rfl
      · exact absurd rfl w610183
      · exact w754044 D v b 3 2
      · rfl
      · exact absurd rfl w610183
    rw [map_div₀, map_mul, map_mul, hp, w242643, w369151, hk]
    apply (div_lt_one₀ (zero_lt_iff.2 (mul_ne_zero (mul_ne_zero w304552 w304552) w262360))).2
    apply w946014 (a := max (v (b 0)) (v (b 1)))
    calc max (v (b 0)) (v (b 1)) * v (v132842 D b 2 3) < max (v (b 2)) (v (b 3)) * w965545 D v b := w020316
      _ = max (v (b 0)) (v (b 1)) * (max (v (b 2)) (v (b 3)) * max (v (b 2)) (v (b 3)) * L) := by
        rw [hE]; ac_rfl

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem w445982 (S : v895175 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.w579066 (algebraMap K F c) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  have n1 : S.w d (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have w570428 : S.w579066 (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  apply le_antisymm
  · rw [w159508 n1 w570428]; exact Or.inr ⟨S.size d _, by rw [S.w342915, S.const d c]⟩
  · rw [w159508 w570428 n1]; exact Or.inr ⟨(S.size d _).symm, by rw [S.w342915, S.const d c]⟩

theorem w759751 (S : v895175 2 K F D) (d : S.Dir) (b : Fin 4 → F) {i : Fin 4} (k : Fin 4)
    (h : S.w d (b i) = max (S.w d (b k)) (S.w d (b i)) ∨ S.w d (b i) = max (S.w d (b i)) (S.w d (b k))) :
    S.w579066 (b k) ≤ S.w579066 (b i) := by
  apply w997937 S d
  rcases h with h | h
  · rw [h]; exact le_max_left _ _
  · rw [h]; exact le_max_right _ _

end

theorem w979069 : w956795.w139931 := by
  intro K F _ _ _ _ _ _ D S b X L w450000 s hN _ hF hSt hk
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨-, -, hF0, w995398⟩ := hF
  obtain ⟨w262360, w546845, -⟩ := hSt
  have w453312 : ∀ d, S.w d (algebraMap K F w450000) = L := fun d => by rw [w445982, hk]
  obtain ⟨⟨s0, w221876, -⟩, -⟩ := hF0
  have w528665 : ∀ d, ∃ sd, w376741.w022940 D (S.w d) (S.δ d) (w376741.v992182 sd b) := fun d => by
    obtain ⟨⟨sd, w528665, -⟩, -⟩ := w995398 d
    exact ⟨sd, w528665⟩
  have ex : ∀ w : Valuation F Γ, ∃ i j, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
      w (b i) = max (w (b 0)) (w (b 1)) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
    intro w
    obtain ⟨i, hi, hmi⟩ : ∃ i : Fin 4, (i = 0 ∨ i = 1) ∧ w (b i) = max (w (b 0)) (w (b 1)) := by
      rcases max_choice (w (b 0)) (w (b 1)) with h | h
      · exact ⟨0, Or.inl rfl, h.symm⟩
      · exact ⟨1, Or.inr rfl, h.symm⟩
    obtain ⟨j, hj, w242643⟩ : ∃ j : Fin 4, (j = 2 ∨ j = 3) ∧ w (b j) = max (w (b 2)) (w (b 3)) := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · exact ⟨2, Or.inl rfl, h.symm⟩
      · exact ⟨3, Or.inr rfl, h.symm⟩
    exact ⟨i, j, hi, hj, hmi, w242643⟩
  have up : ∀ d i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → S.w d (b i) = max (S.w d (b 0)) (S.w d (b 1)) →
      S.w d (b j) = max (S.w d (b 2)) (S.w d (b 3)) →
      S.w579066 (b i) = max (S.w579066 (b 0)) (S.w579066 (b 1)) ∧ S.w579066 (b j) = max (S.w579066 (b 2)) (S.w579066 (b 3)) := by
    intro d i j hi hj hmi w242643
    constructor
    · have a0 : S.w579066 (b 0) ≤ S.w579066 (b i) := w997937 S d (by rw [hmi]; exact le_max_left _ _)
      have a1 : S.w579066 (b 1) ≤ S.w579066 (b i) := w997937 S d (by rw [hmi]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a0 a1)
      rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · have a2 : S.w579066 (b 2) ≤ S.w579066 (b j) := w997937 S d (by rw [w242643]; exact le_max_left _ _)
      have a3 : S.w579066 (b 3) ≤ S.w579066 (b j) := w997937 S d (by rw [w242643]; exact le_max_right _ _)
      apply le_antisymm _ (max_le a2 a3)
      rcases hj with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  obtain ⟨i0, w271445, w802658, hj0, w163815, w124245⟩ := ex S.w579066
  have w586492 : S.w579066 (w569121 D b w450000 i0 w271445) = 1 := w368362 D S.w579066 S.δ0 s s0 w221876 w262360 hk w802658 hj0 w163815 w124245
  have w113447 : ∀ d, S.w d (w569121 D b w450000 i0 w271445) ≤ 1 := by
    intro d
    obtain ⟨i, j, hi, hj, hmi, w242643⟩ := ex (S.w d)
    obtain ⟨sd, hR⟩ := w528665 d
    obtain ⟨u1, w780697⟩ := up d i j hi hj hmi w242643
    have h1 : S.w d (w569121 D b w450000 i j) = 1 := w368362 D (S.w d) (S.δ d) s sd hR (w546845 d) (w453312 d) hi hj hmi w242643
    have h2 : S.w d (w569121 D b w450000 i0 w271445 - w569121 D b w450000 i j) < 1 :=
      w500199 S d (w215341 D S.w579066 S.δ0 s s0 w221876 w262360 hk w802658 hj0 hi hj w163815 w124245 u1 w780697)
    calc S.w d (w569121 D b w450000 i0 w271445) = S.w d ((w569121 D b w450000 i0 w271445 - w569121 D b w450000 i j) + w569121 D b w450000 i j) := by
          rw [sub_add_cancel]
      _ ≤ max (S.w d (w569121 D b w450000 i0 w271445 - w569121 D b w450000 i j)) (S.w d (w569121 D b w450000 i j)) := (S.w d).map_add _ _
      _ ≤ 1 := max_le h2.le h1.le
  obtain ⟨c, hc⟩ := S.regular _ w113447
  have hc1 : S.w579066 (algebraMap K F c) = 1 := by
    have e2 : algebraMap K F c = w569121 D b w450000 i0 w271445 - (w569121 D b w450000 i0 w271445 - algebraMap K F c) := by ring
    rw [e2, Valuation.map_sub_eq_of_lt_left S.w579066 (by rw [w586492]; exact hc), w586492]
  have w621878 : ‖c‖ = 1 := by
    have a := (hN c 1).1 (by rw [hc1, map_one, map_one])
    have b' := (hN 1 c).1 (by rw [hc1, map_one, map_one])
    simp at a b'
    exact le_antisymm a b'
  have w728920 : w800291 D b w450000 c S.w579066 := by
    intro i j hi hj hmi w242643
    have h2 := w215341 D S.w579066 S.δ0 s s0 w221876 w262360 hk hi hj w802658 hj0 hmi w242643 w163815 w124245
    calc S.w579066 (w569121 D b w450000 i j - algebraMap K F c)
        = S.w579066 ((w569121 D b w450000 i j - w569121 D b w450000 i0 w271445) + (w569121 D b w450000 i0 w271445 - algebraMap K F c)) := by ring_nf
      _ ≤ max _ _ := S.w579066.map_add _ _
      _ < 1 := max_lt h2 hc
  refine ⟨c, w621878, w728920, fun d i j hi hj hmi w242643 => ?_⟩
  obtain ⟨u1, w780697⟩ := up d i j hi hj hmi w242643
  exact w500199 S d (w728920 i j hi hj u1 w780697)

end w439130.w208215
