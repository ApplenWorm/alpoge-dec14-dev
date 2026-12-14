import P.M63989

set_option autoImplicit false
noncomputable section
namespace w228282.w787881
open Matrix w228282 w228282.w205746 w810138
open w228282.w642562 (w886607)

theorem w778473 (hA : w228282.w205746.w207974) : w228282.w205746.w171972 := by
  intro g r
  obtain ⟨w929975, w970366⟩ := hA (Fin r) (Fin r)
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = Fintype.card (w613553 g) := ⟨_, rfl⟩
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₁ = 2 * m₀ * m₀ + 3 + 2 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = (r * r + 3 + 2 + k₁ * w929975) * w929975 + k₁ * w929975 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro U X hU
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, X₁ = 2 * (m₀ * (m₀ * X * X)) + 1 := ⟨_, rfl⟩
  have w213584 : 1 ≤ X₁ := by rw [hX₁]; exact Nat.le_add_left 1 _
  let S₀ : Set (Matrix (Fin r) (Fin r) ℤ) := {a | (∃ B B' : w228282.w772616 g r ℤ, B.map (Int.cast : ℤ → ℚ) ∈ U ∧
      B'.map (Int.cast : ℤ → ℚ) ∈ U ∧ (∀ i j, |B i j| ≤ X) ∧ (∀ i j, |B' i j| ≤ X) ∧ a = w458899 B B') ∨
      ∃ i j, a = v940888 i j}
  have w209012 : ∀ a ∈ S₀, ∀ i j, |a i j| ≤ (X₁ : ℤ) := by
    rintro a (⟨B, B', -, -, hB, hB', rfl⟩ | ⟨i', j', rfl⟩) i j
    · have w513829 : ∀ i j, |J (Fin g) ℤ i j| ≤ 1 := w825948
      have h1 := w414957 (B'ᵀ * J (Fin g) ℤ) B _ (X : ℤ)
        (w414957 B'ᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB' j i) w513829) hB i j
      have h2 := w414957 (Bᵀ * J (Fin g) ℤ) B' _ (X : ℤ)
        (w414957 Bᵀ (J (Fin g) ℤ) (X : ℤ) 1 (fun i j => hB j i) w513829) hB' i j
      rw [← hm₀] at h1 h2
      simp only [mul_one] at h1 h2
      have : (X₁ : ℤ) = 2 * ((m₀ : ℤ) * ((m₀ : ℤ) * (X : ℤ) * X)) + 1 := by rw [hX₁]; push_cast; ring
      rw [this, w458899, Matrix.sub_apply]
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · exact w020381 i' j' i j (by exact_mod_cast w213584)
  obtain ⟨-, -, W, -, -, -, w567564, hW, -, -⟩ := w970366 X₁ S₀ 0 (fun i j => by simp) fun a ha =>
    ⟨w209012 a ha, 1, 0, one_pos, w213584, by simp⟩
  have w576170 : ∀ χ' : Matrix (Fin r) (Fin r) ℤ, χ'.map (Int.cast : ℤ → ℚ) ∈ W → w280460 χ' U := by
    intro χ' hχ'
    rw [hW] at hχ'
    have hsym : χ'.IsSymm := Matrix.IsSymm.ext fun i j => by
      have h := hχ' (v940888 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [w739688] at h
      simp only [Matrix.map_apply] at h
      exact_mod_cast (sub_eq_zero.mp h).symm
    refine ⟨hsym, ?_⟩
    have hgen : ∀ w ∈ {A ∈ U | ∃ B : w228282.w772616 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        ∀ w' ∈ {A ∈ U | ∃ B : w228282.w772616 g r ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A},
        (χ'.map (Int.cast : ℤ → ℚ) * w601501 w w').trace = 0 := by
      rintro _ ⟨hw, B, hB, rfl⟩ _ ⟨hw', B', hB', rfl⟩
      rw [← w066425, w422765 _ hsym]
      have h := hχ' (w458899 B B') (Or.inl ⟨B, B', hw, hw', hB, hB', rfl⟩)
      simp only [Matrix.map_apply] at h ⊢
      exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
    exact fun w hw w' hw' => w591914 _ _ hgen w (hU hw) w' (hU hw')
  obtain ⟨χ, hχ, w477261⟩ := w002935 W w567564
  have w234129 : ∀ l, (χ l).IsSymm := fun l => (w576170 _ (hχ l).1).1
  have w941216 : (X₁ + 2) ^ w929975 ≤ (X + 2) ^ (k₁ * w929975) := by
    rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ w929975
    rw [hX₁, hk₁]; exact w058720 m₀ X
  refine ⟨χ, fun l => ⟨w576170 _ (hχ l).1, fun i j => ?_⟩, ?_⟩
  · have h1 := (hχ l).2 i j
    have h2 : (X₁ + 2) ^ w929975 ≤ (X + 2) ^ c :=
      w941216.trans (Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_left _ _))
    calc |χ l i j| ≤ (((X₁ + 2) ^ w929975 : ℕ) : ℤ) := h1
      _ ≤ (((X + 2) ^ c : ℕ) : ℤ) := by exact_mod_cast h2
      _ = ((X : ℤ) + 2) ^ c := by push_cast; ring
  intro s Y n hn w981415 hs hXY hsY w831082
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, N₁ = (X₁ + 2) ^ w929975 := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℕ, X₂ = r * r * (Y * N₁) + Y * Y + Y + 1 := ⟨_, rfl⟩
  have w500582 : 1 ≤ X₂ := by rw [hX₂]; exact Nat.le_add_left 1 _
  have w425066 : Y ≤ X₂ := by
    rw [hX₂]; exact (Nat.le_add_left Y _).trans (Nat.le_add_right _ 1)
  let S : Set (Matrix (Fin r) (Fin r) ℤ) := {A | (∃ b : Fin (r * r) → ℤ, (∀ j, |(b j : ℝ)| ≤ Y) ∧
      (∃ (e : ℕ) (a : Unit → ℤ), 0 < e ∧ (e : ℝ) ≤ Y ∧
        e • ((replicateRow Unit fun l => (n : ℂ) * ((χ l).map Int.cast * s).trace) *ᵥ fun j => (b j : ℂ)) =
          fun i => (a i : ℂ)) ∧ A = ∑ l, b l • χ l) ∨ ∃ i j, A = v940888 i j}
  have hS : ∀ A ∈ S, ∀ i j, |A i j| ≤ (X₂ : ℤ) := by
    rintro A (⟨b, hb, -, rfl⟩ | ⟨i', j', rfl⟩) i j
    · have h := w737190 b χ (Y : ℤ) (N₁ : ℤ) (fun l => by exact_mod_cast hb l)
        (fun l i j => by rw [hN₁]; exact_mod_cast (hχ l).2 i j) i j
      have : ((r * r : ℕ) : ℤ) * ((Y : ℤ) * N₁) ≤ X₂ := by
        exact_mod_cast (show r * r * (Y * N₁) ≤ X₂ by
          rw [hX₂]; exact ((Nat.le_add_right _ (Y * Y)).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1))
      exact h.trans this
    · exact w020381 i' j' i j (by exact_mod_cast w500582)
  have w634621 : ∀ A ∈ S, ∃ (e : ℕ) (z : ℤ), 0 < e ∧ e ≤ X₂ ∧ (e : ℂ) * ∑ i, ∑ j, (A i j : ℂ) * s i j = z := by
    rintro A (⟨b, -, ⟨e, a, he, w925119, w284325⟩, rfl⟩ | ⟨i, j, rfl⟩)
    · refine ⟨e * n, a (), Nat.mul_pos he hn, ?_, ?_⟩
      · have w633562 : e ≤ Y := by exact_mod_cast w925119
        calc e * n ≤ Y * Y := Nat.mul_le_mul w633562 w981415
          _ ≤ X₂ := by
            rw [hX₂]; exact ((Nat.le_add_left _ _).trans (Nat.le_add_right _ Y)).trans (Nat.le_add_right _ 1)
      · have h := congrFun w284325 ()
        simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply] at h
        rw [w842210, ← h]
        push_cast
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [w422765 _ (w234129 l)]
        ring
    · exact ⟨1, 0, one_pos, w500582, by rw [w739688, w096053 hs i j]; simp⟩
  obtain ⟨q, z, L, hq, hqb, hzb, w584240, hL, w240261, hK⟩ := w970366 X₂ S s
    (fun i j => (hsY i j).trans (by exact_mod_cast w425066)) (fun A hA => ⟨hS A hA, w634621 A hA⟩)
  have w089837 : (X₂ + 2) ^ w929975 ≤ (Y + 2) ^ c := by
    have hN1 : 1 ≤ N₁ := by rw [hN₁]; exact Nat.one_le_pow _ _ (by omega)
    have w381300 : N₁ ≤ (Y + 2) ^ (k₁ * w929975) := by
      rw [hN₁]; exact w941216.trans (Nat.pow_le_pow_left (by omega) _)
    have h1 : X₂ + 2 ≤ (Y + 2) ^ (r * r + 3 + 2 + k₁ * w929975) := by
      rw [pow_add, hX₂]
      exact (w596892 (r * r) Y N₁ hN1).trans (Nat.mul_le_mul le_rfl w381300)
    calc (X₂ + 2) ^ w929975 ≤ ((Y + 2) ^ (r * r + 3 + 2 + k₁ * w929975)) ^ w929975 := Nat.pow_le_pow_left h1 w929975
      _ = (Y + 2) ^ ((r * r + 3 + 2 + k₁ * w929975) * w929975) := by rw [← pow_mul]
      _ ≤ (Y + 2) ^ c := Nat.pow_le_pow_right (by omega) (by rw [hc]; exact Nat.le_add_right _ _)
  have w190203 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have w992721 : ∀ i j, z j i = z i j := by
    intro i j
    have h := w240261 (v940888 i j) (Or.inr ⟨i, j, rfl⟩)
    have h' : s i j + (z i j : ℂ) / q - (s j i + (z j i : ℂ) / q) = 0 :=
      (w739688 (R := ℂ) i j (fun a b => s a b + (z a b : ℂ) / q)).symm.trans h
    rw [w096053 hs i j] at h'
    have h'' : (z i j : ℂ) / q = z j i / q := by linear_combination h'
    rw [div_left_inj' w190203] at h''
    exact_mod_cast h''.symm
  refine ⟨q, z, L, hq, hqb.trans w089837, fun i j => (hzb i j).trans (by exact_mod_cast w089837),
    w799569 w584240 w089837, ?_, ?_, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => by simp only [w733864, Matrix.smul_apply, Matrix.map_apply, w992721 i j]
  · intro S' hS'
    exact Matrix.IsSymm.ext fun i j => by
      have h := (hL S').1 hS' (v940888 i j) (Or.inr ⟨i, j, rfl⟩)
      rw [w739688] at h
      exact (sub_eq_zero.mp h).symm
  · intro w hw w' hw'
    refine (hL _).2 ?_
    rintro a (⟨b, -, -, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [w842210]
      exact Finset.sum_eq_zero fun l _ => by
        rw [← w422765 _ (w234129 l), (w576170 _ (hχ l).1).2 w hw w' hw', mul_zero]
    · rw [w739688, w096053 (w573579 w w') i j, sub_self]
  · have w536605 : ∀ i j, (s + v708981 (w343542 (w733864 q z))) i j = s i j + (z i j : ℂ) / q := fun i j => by
      simp [v708981, w343542, w733864, div_eq_inv_mul]
    refine (hK ℂ _).2 fun a ha => ?_
    simp only [w536605]
    exact w240261 a ha
  · rintro χ' hP ⟨β, hβ⟩ S' hS'
    have hW' : χ'.map (Int.cast : ℤ → ℚ) ∈ W := by
      rw [hW]
      rintro a (⟨B, B', hw, hw', -, -, rfl⟩ | ⟨i, j, rfl⟩)
      · have := hP.2 _ hw _ hw'
        rw [← w066425, w422765 _ hP.1] at this
        simp only [Matrix.map_apply] at this ⊢
        exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
      · rw [w739688]; simp only [Matrix.map_apply]; rw [w096053 hP.1 i j]; simp
    obtain ⟨t, ht⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (w477261 hW')
    obtain ⟨N, hN, m, hm⟩ := w542386 t
    have w943548 : ∀ i j, ∑ l, m l * χ l i j = (N : ℤ) * χ' i j := by
      intro i j
      have := congrFun (congrFun ht i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this
      have h2 : ((∑ l, m l * χ l i j : ℤ) : ℚ) = ((N * χ' i j : ℤ) : ℚ) := by
        push_cast
        simp only [← hm, mul_assoc, ← Finset.mul_sum, this]
      exact_mod_cast h2
    have w023342 : ∀ (R : Type) [CommRing R] (i j : Fin r),
        (((∑ l, m l • χ l) i j : ℤ) : R) = (N : R) * (χ' i j : R) := by
      intro R _ i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [w943548 i j]; push_cast; ring
    have key : ∑ l, (m l : ℂ) * ((χ l).map Int.cast * s).trace = (N : ℂ) * β := by
      have e1 : ∀ l, ((χ l).map (Int.cast : ℤ → ℂ) * s).trace = ∑ i, ∑ j, (χ l i j : ℂ) * s i j :=
        fun l => w422765 _ (w234129 l) s
      simp only [e1]
      rw [← w842210 m χ s, ← hβ, w422765 _ hP.1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w023342 ℂ i j, mul_assoc]
    obtain ⟨q', hq', hmem⟩ := w831082 m (by
      refine ⟨β.den, fun _ => n * N * β.num, β.den_pos, ?_⟩
      funext u
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.mulVec, dotProduct, Matrix.replicateRow_apply]
      have e2 : ∑ x, (n : ℂ) * ((χ x).map Int.cast * s).trace * (m x : ℂ) =
          n * ∑ x, (m x : ℂ) * ((χ x).map Int.cast * s).trace := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      rw [e2, key]
      have hb : ((β * β.den : ℚ) : ℂ) = ((β.num : ℚ) : ℂ) := by rw [Rat.mul_den_eq_num]
      push_cast at hb ⊢
      linear_combination ((n : ℂ) * N) * hb)
    have hz : ∑ l, (((q' • m) l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0 :=
      Submodule.span_induction (p := fun x _ => ∑ l, ((x l : ℤ) : ℚ) * ∑ i, ∑ j, (χ l i j : ℚ) * S' i j = 0)
        (fun x hx => by
          obtain ⟨hxb, e, a, he, w925119, w284325⟩ := hx
          rw [← w842210 x χ S']
          exact (hL S').1 hS' _ (Or.inl ⟨x, hxb, ⟨e, a, he, w925119, w284325⟩, rfl⟩))
        (by simp)
        (fun x y _ _ hx hy => by
          simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hx, hy, add_zero])
        (fun c x _ hx => by
          simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero])
        hmem
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc, ← Finset.mul_sum] at hz
    rw [← w842210 m χ S'] at hz
    simp only [w023342 ℚ] at hz
    rw [w422765 _ hP.1]
    simp only [mul_assoc, ← Finset.mul_sum] at hz
    rcases mul_eq_zero.1 hz with h | h
    · exact absurd (by exact_mod_cast h) hq'
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (by exact_mod_cast h) hN.ne'
    exact h
