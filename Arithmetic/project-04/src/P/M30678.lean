import P.M05259
import P.M28784

noncomputable section

open w439130.V.w618655

namespace w439130.w705092.Cone

private lemma w315811 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔ O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      refine ⟨0, ?_⟩
      simp only [map_zero, mul_zero] at hb ⊢
      exact ((map_eq_zero φ).1 hb.symm).symm
    · refine ⟨⟨x / y, ?_⟩, div_mul_cancel₀ x hy⟩
      rw [ValuationSubring.mem_comap, map_div₀, ← hb, mul_div_assoc, div_self ((map_ne_zero φ).2 hy), mul_one]
      exact b.2

private lemma w921214 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x : K) : (O.comap φ).valuation x = 1 ↔ O.valuation (φ x) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, ← map_one (O.comap φ).valuation, ← map_one O.valuation, ← map_one φ,
    w315811, w315811]

private lemma w181207 (Q : System) (hQ : Q.v602443) {K : Type} [Field K] [CharZero K]
    (x : Fin Q.N → K) (hx : Q.w884527 x) (hgen : gen x = ⊤) {r : ℕ} (w : Fin r → K)
    (hw : insert 0 (Set.range w) = insert 0 (Set.range (Q.pow x))) :
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range w)) K := by
  set F := IntermediateField.adjoin ℚ (Set.range w)
  obtain ⟨-, hwt, -, -⟩ := hQ.point K x hx
  have hint : ∀ y ∈ Set.range x, IsIntegral F y := by
    rintro _ ⟨p, rfl⟩
    by_cases hp : 0 < Q.wt p
    · have hmem : Q.pow x p ∈ F := by
        have h : Q.pow x p ∈ insert 0 (Set.range w) := hw ▸ Set.mem_insert_of_mem _ ⟨p, rfl⟩
        rcases h with h | ⟨q, hq⟩
        · rw [h]
          exact F.zero_mem
        · rw [← hq]
          exact IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩
      have hd : 0 < Q.W / (Q.wt p).toNat := by
        have hle : Q.wt p ≤ Q.W := Int.le_of_dvd (by exact_mod_cast hQ.weights.1) (hQ.weights.2.1 p hp.ne')
        exact Nat.div_pos (by omega) (by omega)
      refine IsIntegral.of_pow hd ?_
      have w462571 : x p ^ (Q.W / (Q.wt p).toNat) = Q.pow x p := by simp [System.pow, hp]
      rw [w462571]
      exact isIntegral_algebraMap (x := (⟨_, hmem⟩ : F))
    · rcases hwt p (not_lt.1 hp) with h | ⟨-, h⟩ <;> rw [h]
      · exact isIntegral_zero
      · exact isIntegral_one
  have hfd := IntermediateField.finiteDimensional_adjoin hint
  have htop : IntermediateField.adjoin F (Set.range x) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (IntermediateField.adjoin F (Set.range x)).restrictScalars ℚ := by
      rw [IntermediateField.restrictScalars_adjoin]
      have hle : gen x ≤ IntermediateField.adjoin ℚ ((F : Set K) ∪ Set.range x) :=
        IntermediateField.adjoin.mono _ _ _ Set.subset_union_right
      exact hle (hgen ▸ IntermediateField.mem_top)
    exact hy
  rw [htop] at hfd
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma w167944 {G : Type} [LinearOrderedCommGroupWithZero G] {α s s' t u v b B g : G}
    {m i d M : ℕ} (h₁ : α ^ m * s ≤ t) (h₂ : t ^ i * u * v ≤ s' ^ i * b ^ d * g ^ M) (h₃ : s' ≤ s) (h₄ : b ≤ B)
    (hs : s ≠ 0) : α ^ (m * i) * (u * v) ≤ B ^ d * g ^ M := by
  have hp : 0 < s ^ i := pow_pos (zero_lt_iff.2 hs) _
  rw [← mul_le_mul_iff_right₀ hp]
  calc s ^ i * (α ^ (m * i) * (u * v)) = (α ^ m * s) ^ i * u * v := by
        rw [pow_mul, mul_pow]
        simp only [mul_assoc, mul_left_comm]
    _ ≤ t ^ i * u * v := mul_le_mul' (mul_le_mul' (pow_le_pow_left' h₁ i) le_rfl) le_rfl
    _ ≤ s' ^ i * b ^ d * g ^ M := h₂
    _ ≤ s ^ i * (B ^ d * g ^ M) := by
        rw [← mul_assoc]
        exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' h₃ i) (pow_le_pow_left' h₄ d)) le_rfl


theorem w460646 : w053569 := by
  intro hT Q hQ hW K L _ _ _ _ n c j e x D hn hx hgen hsplit hc
  obtain ⟨P, ⟨t, ht⟩, hP, hrange, w107972⟩ := hW K L c x hx hgen hsplit hc
  have hfin := w181207 Q hQ x hx hgen (P.w 4) hrange
  obtain ⟨f, w029106, hf⟩ := hT ℚ K n Q.E (j * t) e P D hn hfin hP
  refine ⟨f, w029106, fun O hO => ?_⟩
  set φ := algebraMap K L with hφ
  have w494166 : ∀ q : ℚ, algebraMap ℚ K q ∈ O.comap φ := fun q => by
    rw [ValuationSubring.mem_comap]
    simpa using hO q
  obtain ⟨u, hu, hbound⟩ := hf (O.comap φ) w494166
  refine ⟨u, fun hg i => ?_, fun a ha B hB w462571 p => ?_⟩
  · obtain ⟨l', hl'⟩ := (w107972 O hO).2 hg
    exact (w921214 φ O _).1
      (hu ⟨l', fun l => (w315811 φ O _ _).2 (hl' l)⟩ i)
  obtain ⟨l₀, hl₀⟩ := hP.2.1 1
  haveI : Nonempty (Fin P.len) := ⟨l₀⟩
  obtain ⟨s, hs⟩ := Finite.exists_max fun l => O.valuation (φ (P.w 1 l))
  obtain ⟨q, hq⟩ := Finite.exists_max fun l => O.valuation (φ (P.w 4 l))
  set b : K := if O.valuation (φ (P.w 4 q)) ≤ 1 then 1 else P.w 4 q with hb
  have hb₁ : O.valuation (φ 1) ≤ O.valuation (φ b) := by
    rw [hb]
    split_ifs with h
    · exact le_rfl
    · rw [map_one, map_one]
      exact (not_le.1 h).le
  have w207071 : ∀ l, O.valuation (φ (P.w 4 l)) ≤ O.valuation (φ b) := by
    intro l
    rw [hb]
    split_ifs with h
    · rw [map_one, map_one]
      exact (hq l).trans h
    · exact hq l
  have w224255 : O.valuation (φ b) ≤ B := by
    rw [hb]
    split_ifs with h
    · rw [map_one, map_one]
      exact hB
    · have hmem : P.w 4 q ∈ insert 0 (Set.range (Q.pow x)) := hrange ▸ Set.mem_insert_of_mem _ ⟨q, rfl⟩
      rcases hmem with h0 | ⟨p', hp'⟩
      · rw [h0, map_zero, map_zero]
        exact zero_le
      · rw [← hp']
        exact w462571 p'
  have hs₀ : O.valuation (φ (P.w 1 s)) ≠ 0 := by
    intro h
    have h' := hs l₀
    rw [h] at h'
    exact hl₀ ((map_eq_zero φ).1 ((Valuation.zero_iff _).1 (le_antisymm h' zero_le)))
  obtain ⟨l, hl⟩ := (w107972 O hO).1 a ha s
  have hmem : Q.pow x p ∈ insert 0 (Set.range (P.w 4)) := hrange ▸ Set.mem_insert_of_mem _ ⟨p, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p', Q.pow x p ^ e * f = P.w 4 p' ^ e * f ∨ Q.pow x p ^ e = 0 := by
    rcases hmem with h0 | ⟨p', hp'⟩
    · rcases Nat.eq_zero_or_pos e with he | he
      · exact ⟨s, Or.inl (by simp [he])⟩
      · exact ⟨s, Or.inr (by rw [h0]; exact zero_pow he.ne')⟩
    · exact ⟨p', Or.inl (by rw [hp'])⟩
  rcases hp' with hp' | hp'
  swap
  · rw [hp', zero_mul, map_zero, mul_zero, map_zero]
    exact zero_le
  have hB' : 1 ≤ (O.comap φ).valuation b := by
    rw [← map_one (O.comap φ).valuation]
    exact (w315811 φ O 1 b).2 hb₁
  obtain ⟨l', hl'⟩ := hbound _ hB' (fun r => (w315811 φ O _ _).2 (w207071 r)) l p'
  rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, w315811] at hl'
  rw [hp', ht, show j * (P.m * t) = P.m * (j * t) by ring]
  rw [show j * t * P.m = P.m * (j * t) by ring] at hl'
  simp only [map_mul, map_pow] at hl' hl ⊢
  exact w167944 hl hl' (hs l') w224255 hs₀

end w439130.w705092.Cone
