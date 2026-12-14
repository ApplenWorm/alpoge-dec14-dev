import P.M40873

noncomputable section

open w439130.V.w052580

namespace w439130.w772194

namespace w015177

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem w295395 {O : ValuationSubring K} {ι : Type} {x : ι → K} {b : ι} (hb : x b ≠ 0)
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) (a : ι) : x a / x b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 hb)]
  exact hmax a

variable [CharZero k] {ξ : Fin n → K} {D : Fin n → Derivation k K K}

theorem w919472 (hξ : IsTranscendenceBasis k ξ)
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    {M : ℕ} {x : Fin M → K} (hx : ∀ b, x b ≠ 0) (L : Fin M → (Fin (n + 1) → Fin M) → k)
    {O : ValuationSubring K} (hO : ∀ a : k, algebraMap k K a ∈ O) {b : Fin M}
    (hmax : ∀ a, O.valuation (x a) ≤ O.valuation (x b)) :
    w396313 k n (O : Set K) ((v137121 (fun a α => algebraMap k K (L a α)) x (w540563 x D) /
      x b ^ (n + 2)) • w172914 k n ξ) := by
  have hy := w295395 (hx b) hmax
  have e : v137121 (fun a α => algebraMap k K (L a α)) x (w540563 x D) / x b ^ (n + 2) =
      ∑ a, ∑ α, (algebraMap k K (L a α) * (x a / x b)) *
        v015178 (w540563 (fun i => x i / x b) D) α := by
    unfold v137121
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [w887663 x D b (hx b) α]
    field_simp [hx b]
    ring
  rw [e, Finset.sum_smul]
  refine w065569 _ _ fun a _ => ?_
  rw [Finset.sum_smul]
  refine w065569 _ _ fun α _ => ?_
  rw [mul_smul, w789679 hξ hD]
  refine w396313.smul (mul_mem (hO _) (hy a)) (w065569 _ _ fun c _ => ?_)
  exact w396313.smul (mul_mem (pow_mem (neg_mem (one_mem O)) _) (hy _))
    (w548413 fun i => hy _)

end w015177

open w015177

theorem w027454 : w127009 := by
  intro k K _ _ _ _ n Y ξ D l ζ hN m j s hjm hs hS
  obtain ⟨hξ, hD, hζ, w286148, -⟩ := hN
  set T : w187923 k K n m := PiTensorProduct.tprod K fun _ : Fin m => w172914 k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨⟨ξ, hξ⟩, m, fun i => (s * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hs (by simp [he])) (pow_ne_zero _ hζ))
      (w119602 hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have w313712 : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have w713276 : e i₀ ≠ 0 := fun h => by simp [h] at w313712
  have hxb := Y.x_ne b
  have hW : w396313 k n (O : Set K) ((e i₀ * ζ / Y.x b ^ (n + 2)) • w172914 k n ξ) := by
    have h := w919472 hξ hD Y.x_ne (l i₀) hO hb
    rw [w286148 i₀] at h
    exact h
  have hd : s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one w313712) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (s * Y.x b ^ ((n + 2) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ w313712 hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have hω : (s * e i * ζ ^ m) • T = (s * Y.x b ^ ((n + 2) * m) * e i / e i₀ ^ m) •
      (PiTensorProduct.tprod K fun _ : Fin m => (e i₀ * ζ / Y.x b ^ (n + 2)) • w172914 k n ξ :
        w187923 k K n m) := by
    have w462571 := (PiTensorProduct.tprod K).map_smul_univ
      (fun _ : Fin m => e i₀ * ζ / Y.x b ^ (n + 2)) fun _ => w172914 k n ξ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w462571
    rw [w462571, hT, smul_smul]
    congr 1
    have hX : Y.x b ^ (n + 2) ≠ 0 := pow_ne_zero _ hxb
    rw [pow_mul, div_pow, mul_pow]
    generalize Y.x b ^ (n + 2) = X at hX ⊢
    field_simp
  change w818004 k n m (O : Set K) ((s * e i * ζ ^ m) • T)
  rw [hω]
  exact w265424 hd hW

end w439130.w772194
