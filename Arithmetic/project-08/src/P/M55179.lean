import P.M31420

namespace w387988

namespace w026628

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ψ : AddChar (ZMod p) K}

theorem w347068 (ψ : AddChar (ZMod p) K) (x : ZMod p) : ψ x ≠ 0 := by
  intro h
  have := ψ.map_add_eq_mul x (-x)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

theorem v635489 (hψ : ψ ≠ 1) : (p : K) ≠ 0 := by
  intro hp
  have : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  have h1 : ψ 1 ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have h2 : (ψ 1 - 1) ^ p = 0 := by rw [sub_pow_char, h1, one_pow, sub_self]
  exact (AddChar.zmod_char_ne_one_iff p ψ).1 hψ
    (sub_eq_zero.1 ((pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).1 h2))

theorem w161251 (hψ : ψ ≠ 1) (x : ZMod p) :
    ∑ t : ZMod p, ψ (x * t) = if x = 0 then (p : K) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ψ) x (AddChar.IsPrimitive.of_ne_one hψ)
  simp_rw [mul_comm x]
  rw [h, ZMod.card]
  split_ifs <;> simp

theorem w954368 (ψ : AddChar (ZMod p) K) (a₀ a b t u : ZMod p) :
    ψ (-a₀ * (t + u) ^ 2) * ψ (a * (t + u) ^ 2 + b * (t + u)) =
      ψ ((a - a₀) * u ^ 2 + b * u) * ψ ((a - a₀) * t ^ 2 + (b + 2 * (a - a₀) * u) * t) := by
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem w976418 {ι : Type} (hψ : ψ ≠ 1) (S : Finset ι) (a b : ι → ZMod p)
    (c : ι → K) (a₀ : ZMod p) (ha : ∀ i ∈ S, a i = a₀)
    (h : ∀ t : ZMod p, ∑ i ∈ S, c i * ψ (a i * t ^ 2 + b i * t) = 0) (β : ZMod p) :
    ∑ i ∈ S with b i = β, c i = 0 := by
  have h' : ∀ t : ZMod p, ∑ i ∈ S, c i * ψ (b i * t) = 0 := by
    intro t
    have e : ∑ i ∈ S, c i * ψ (a i * t ^ 2 + b i * t) =
        ψ (a₀ * t ^ 2) * ∑ i ∈ S, c i * ψ (b i * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ha i hi, AddChar.map_add_eq_mul]
      ring
    have := h t
    rw [e] at this
    exact (mul_eq_zero.1 this).resolve_left (w347068 ψ _)
  have key : (p : K) * ∑ i ∈ S with b i = β, c i = 0 := by
    calc (p : K) * ∑ i ∈ S with b i = β, c i
        = ∑ i ∈ S, c i * ∑ t : ZMod p, ψ ((b i - β) * t) := by
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [w161251 hψ]
          simp only [sub_eq_zero]
          split_ifs <;> ring
      _ = ∑ t : ZMod p, ψ (-β * t) * ∑ i ∈ S, c i * ψ (b i * t) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
          rw [show (b i - β) * t = -β * t + b i * t by ring, AddChar.map_add_eq_mul]
          ring
      _ = 0 := by simp [h']
  exact (mul_eq_zero.1 key).resolve_left (v635489 hψ)

theorem w056366 {ι : Type} (S : Finset ι) (b : ι → ZMod p) (β α : ZMod p) (m : ℕ)
    (hα : α ≠ 0) (h2 : (2 : ZMod p) ≠ 0) (hm : m < p) (hp : S.card * m < p) :
    ∃ d : ZMod p, ∀ i ∈ S, ∀ j < m, b i + 2 * α * j * d ≠ β + 2 * α * m * d := by
  classical
  let f : ι × ℕ → ZMod p := fun x => (b x.1 - β) / (2 * α * ((m : ZMod p) - x.2))
  obtain ⟨d, -, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (S ×ˢ Finset.range m).image f) (t := Finset.univ) (by
      calc _ ≤ (S ×ˢ Finset.range m).card := Finset.card_image_le
        _ = S.card * m := by rw [Finset.card_product, Finset.card_range]
        _ < p := hp
        _ = Finset.univ.card := by rw [Finset.card_univ, ZMod.card])
  refine ⟨d, fun i hi j hj he => hd (Finset.mem_image.2
    ⟨(i, j), Finset.mem_product.2 ⟨hi, Finset.mem_range.2 hj⟩, ?_⟩)⟩
  have w242643 : (m : ZMod p) - j ≠ 0 := by
    rw [← Nat.cast_sub hj.le, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hj) hdvd
    omega
  simp only [f]
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero h2 hα) w242643)]
  linear_combination he

theorem w066771 (hψ : ψ ≠ 1) (k : ℕ) :
    ∀ {ι : Type} (S : Finset ι) (a b : ι → ZMod p) (c : ι → K),
      (S.image a).card ≤ k → (S.card + 1) ^ 2 ^ k < p →
      (∀ t : ZMod p, ∑ i ∈ S, c i * ψ (a i * t ^ 2 + b i * t) = 0) →
      ∀ α β : ZMod p, ∑ i ∈ S with a i = α ∧ b i = β, c i = 0 := by
  induction k with
  | zero =>
    intro ι S a b c hk _ _ α β
    have hS : S = ∅ := by simpa using hk
    simp [hS]
  | succ k ih =>
    intro ι S a b c hk hp h α β
    by_cases hc : ∀ i ∈ S, a i = α
    · rw [Finset.filter_congr (q := fun i => b i = β) fun i hi => by simp [hc i hi]]
      exact w976418 hψ S a b c α hc h β
    push Not at hc
    obtain ⟨i₀, hi₀, w713276⟩ := hc
    set a₀ := a i₀ with ha₀
    have hα : α - a₀ ≠ 0 := sub_ne_zero.2 (Ne.symm w713276)
    set S₀ := S.filter (a · = a₀) with w209012
    set S₁ := S.filter (fun i => ¬ a i = a₀) with hS₁
    set m := S₀.card with hm
    have hcard : S₀.card + S₁.card = S.card := Finset.card_filter_add_card_filter_not _
    have hR : 1 ≤ S.card := Finset.card_pos.2 ⟨i₀, hi₀⟩
    have hsq : (S.card + 1) ^ 2 ≤ (S.card + 1) ^ 2 ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
    have w431311 : 4 < p := by
      have : 2 ^ 2 ≤ (S.card + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have h2 : (2 : ZMod p) ≠ 0 := by
      rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
      intro hdvd
      have := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have w944736 : m ≤ S.card := by rw [hm, ← hcard]; omega
    have w907243 : S.card * m < p := by
      calc S.card * m ≤ S.card * S.card := Nat.mul_le_mul_left _ w944736
        _ < (S.card + 1) ^ 2 := by nlinarith
        _ < p := lt_of_le_of_lt hsq hp
    have w467552 : S.card < p :=
      lt_of_lt_of_le (by nlinarith : S.card < (S.card + 1) ^ 2) (lt_of_le_of_lt hsq hp).le
    obtain ⟨d, hd⟩ := w056366 S b β (α - a₀) m hα h2 (by omega) w907243
    set P : K[X] := ∏ i ∈ S₀, (X - C (ψ (b i * d))) with hP
    have hPdeg : P.natDegree = m := natDegree_finsetProd_X_sub_C_eq_card _ _
    have w815787 : P.Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
    have w240754 : ∀ i ∈ S₀, ∑ j ∈ Finset.range (m + 1), P.coeff j * ψ (b i * d) ^ j = 0 := by
      intro i hi
      rw [← hPdeg, ← eval_eq_sum_range, hP, eval_prod]
      exact Finset.prod_eq_zero hi (by simp)
    have hnew : ∀ t : ZMod p, ∑ x ∈ S₁ ×ˢ Finset.range (m + 1),
        P.coeff x.2 * c x.1 * ψ ((a x.1 - a₀) * (x.2 * d) ^ 2 + b x.1 * (x.2 * d)) *
          ψ ((a x.1 - a₀) * t ^ 2 + (b x.1 + 2 * (a x.1 - a₀) * x.2 * d) * t) = 0 := by
      intro t
      let T : ι → ℕ → K := fun i j => P.coeff j *
        (c i * (ψ (-a₀ * (t + j * d) ^ 2) * ψ (a i * (t + j * d) ^ 2 + b i * (t + j * d))))
      have w264725 : ∑ i ∈ S, ∑ j ∈ Finset.range (m + 1), T i j = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        calc ∑ i ∈ S, T i j = P.coeff j * ψ (-a₀ * (t + j * d) ^ 2) *
              ∑ i ∈ S, c i * ψ (a i * (t + j * d) ^ 2 + b i * (t + j * d)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [h, mul_zero]
      have w579418 : ∑ i ∈ S₀, ∑ j ∈ Finset.range (m + 1), T i j = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hai : a i = a₀ := (Finset.mem_filter.1 hi).2
        calc ∑ j ∈ Finset.range (m + 1), T i j = c i * ψ (b i * t) *
              ∑ j ∈ Finset.range (m + 1), P.coeff j * ψ (b i * d) ^ j := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp only [T]
              rw [hai, ← AddChar.map_add_eq_mul,
                show -a₀ * (t + j * d) ^ 2 + (a₀ * (t + j * d) ^ 2 + b i * (t + j * d)) =
                  b i * t + j • (b i * d) by rw [nsmul_eq_mul]; ring,
                AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
              ring
          _ = 0 := by rw [w240754 i hi, mul_zero]
      have w220781 : ∑ i ∈ S₁, ∑ j ∈ Finset.range (m + 1), T i j = 0 := by
        have := Finset.sum_filter_add_sum_filter_not S (a · = a₀)
          (fun i => ∑ j ∈ Finset.range (m + 1), T i j)
        rw [w264725, w579418, zero_add] at this
        exact this
      rw [Finset.sum_product, ← w220781]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [T]
      rw [w954368]
      ring_nf
    have w102701 : ((S₁ ×ˢ Finset.range (m + 1)).image fun x => a x.1 - a₀) ⊆
        ((S.image a).erase a₀).image (· - a₀) := by
      intro y hy
      obtain ⟨⟨i, j⟩, hx, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨hi, -⟩ := Finset.mem_product.1 hx
      obtain ⟨hiS, hia⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_image.2 ⟨a i, Finset.mem_erase.2 ⟨hia, Finset.mem_image_of_mem a hiS⟩, rfl⟩
    have hk' : ((S₁ ×ˢ Finset.range (m + 1)).image fun x => a x.1 - a₀).card ≤ k := by
      calc _ ≤ (((S.image a).erase a₀).image (· - a₀)).card := Finset.card_le_card w102701
        _ ≤ ((S.image a).erase a₀).card := Finset.card_image_le
        _ = (S.image a).card - 1 :=
          Finset.card_erase_of_mem (Finset.mem_image_of_mem a hi₀)
        _ ≤ k := by omega
    have hp' : ((S₁ ×ˢ Finset.range (m + 1)).card + 1) ^ 2 ^ k < p := by
      rw [Finset.card_product, Finset.card_range]
      calc (S₁.card * (m + 1) + 1) ^ 2 ^ k ≤ ((S.card + 1) ^ 2) ^ 2 ^ k :=
            Nat.pow_le_pow_left (by nlinarith) _
        _ = (S.card + 1) ^ 2 ^ (k + 1) := by rw [← pow_mul, ← pow_succ']
        _ < p := hp
    have w213212 := ih (S₁ ×ˢ Finset.range (m + 1)) (fun x => a x.1 - a₀)
      (fun x => b x.1 + 2 * (a x.1 - a₀) * x.2 * d)
      (fun x => P.coeff x.2 * c x.1 * ψ ((a x.1 - a₀) * (x.2 * d) ^ 2 + b x.1 * (x.2 * d)))
      hk' hp' hnew (α - a₀) (β + 2 * (α - a₀) * m * d)
    have w107372 : ((S₁ ×ˢ Finset.range (m + 1)).filter fun x : ι × ℕ => a x.1 - a₀ = α - a₀ ∧
        b x.1 + 2 * (a x.1 - a₀) * x.2 * d = β + 2 * (α - a₀) * m * d) =
        (S.filter fun i => a i = α ∧ b i = β) ×ˢ {m} := by
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
        hS₁]
      constructor
      · rintro ⟨⟨⟨hi, -⟩, hj⟩, ha, hb⟩
        have ha' : a i = α := sub_left_injective ha
        rw [ha'] at hb
        rcases (show j < m ∨ j = m by omega) with hj | rfl
        · exact absurd hb (hd i hi j hj)
        · exact ⟨⟨hi, ha', by linear_combination hb⟩, rfl⟩
      · rintro ⟨⟨hi, ha, hb⟩, rfl⟩
        refine ⟨⟨⟨hi, ?_⟩, by omega⟩, by rw [ha], by rw [ha, hb]⟩
        rw [ha]
        exact Ne.symm w713276
    rw [w107372, Finset.sum_product] at w213212
    simp only [Finset.sum_singleton] at w213212
    have hlead : P.coeff m = 1 := by rw [← hPdeg]; exact w815787.coeff_natDegree
    have hsum : ∑ i ∈ S with a i = α ∧ b i = β,
        P.coeff m * c i * ψ ((a i - a₀) * (m * d) ^ 2 + b i * (m * d)) =
        ψ ((α - a₀) * (m * d) ^ 2 + β * (m * d)) * ∑ i ∈ S with a i = α ∧ b i = β, c i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨-, ha, hb⟩ := Finset.mem_filter.1 hi
      rw [hlead, ha, hb]
      ring
    rw [hsum] at w213212
    exact (mul_eq_zero.1 w213212).resolve_left (w347068 ψ _)

end w026628

theorem w397844 : w026628 := by
  intro p _ K _ ψ s c hψ hp h z hz
  have := w026628.w066771 hψ s.card s Prod.fst Prod.snd c
    Finset.card_image_le hp h z.1 z.2
  rw [Finset.filter_congr (q := (· = z)) fun x _ => by simp [Prod.ext_iff],
    Finset.filter_eq'] at this
  simpa [hz] using this

end w387988
