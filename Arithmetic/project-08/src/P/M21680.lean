module

public import P.M42648

@[expose] public section

namespace w387988

open Finset Real w844452

private def w899201 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) : ZMod p :=
  α * (u.1 : ZMod p) * (t.1 : ZMod p) + β * ((u.1 : ZMod p) * (t.2 : ZMod p) +
    (u.2 : ZMod p) * (t.1 : ZMod p)) + γ * (u.2 : ZMod p) * (t.2 : ZMod p)

private lemma w021760 {p : ℕ} (α β γ : ZMod p) (u t : ℤ × ℤ) :
    w899201 α β γ u t = w899201 α β γ t u := by
  unfold w899201; ring

private def w892601 {p : ℕ} [Fact p.Prime] (α β γ y : ZMod p) : ZMod p :=
  if β + γ * y = 0 then -β / γ else -(α + β * y) / (β + γ * y)

private lemma w535713 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p} (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) : Function.Injective (w892601 α β γ) := by
  intro y y' h
  unfold w892601 at h
  split_ifs at h with h1 h2 h2
  · have : γ * (y - y') = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hγ
    · exact sub_eq_zero.mp h3
  · exfalso; apply hd
    rw [div_eq_div_iff hγ h2] at h
    linear_combination h
  · exfalso; apply hd
    rw [div_eq_div_iff h1 hγ] at h
    linear_combination -h
  · rw [div_eq_div_iff h1 h2] at h
    have : (α * γ - β ^ 2) * (y - y') = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h3 | h3
    · exact absurd h3 hd
    · exact sub_eq_zero.mp h3

private lemma w161184 {p : ℕ} [Fact p.Prime] {α β γ : ZMod p}
    (hd : α * γ - β ^ 2 ≠ 0) {x₁ x₂ y₁ y₂ : ZMod p} (hx : x₁ ≠ 0) (hy : y₁ ≠ 0)
    (h : α * x₁ * y₁ + β * (x₁ * y₂ + x₂ * y₁) + γ * x₂ * y₂ = 0) :
    x₂ / x₁ = w892601 α β γ (y₂ / y₁) := by
  have hx2 : x₂ = x₂ / x₁ * x₁ := (div_mul_cancel₀ x₂ hx).symm
  have hy2 : y₂ = y₂ / y₁ * y₁ := (div_mul_cancel₀ y₂ hy).symm
  generalize x₂ / x₁ = x at hx2 ⊢
  generalize y₂ / y₁ = y at hy2 ⊢
  subst hx2 hy2
  have E : α + β * x + β * y + γ * x * y = 0 := by
    have : x₁ * y₁ * (α + β * x + β * y + γ * x * y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero hx hy)
    · exact h'
  unfold w892601
  split_ifs with hb
  · exfalso; apply hd
    have h1 : α + β * y = 0 := by linear_combination E - x * hb
    linear_combination γ * h1 - β * hb
  · rw [eq_div_iff hb]; linear_combination E

private lemma w936477 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  set w720778 := Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M
  have w434634 : #w720778 = (2 * N + 1) * (2 * M + 1) := by
    rw [card_product, Int.card_Icc, Int.card_Icc]; congr 1 <;> omega
  have hsub : {z ∈ w720778 ×ˢ w720778 | z.1.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} ⊆
      ({((0 : ℤ), (0 : ℤ))} ×ˢ w720778) ∪
        ({u ∈ w720778 | u.1 = 0} ×ˢ {t ∈ w720778 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) := by
    rintro ⟨⟨u₁, w188269⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [w720778, mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨⟨hu1, w826580⟩, hu2, w469982⟩, ht⟩, h1, h2⟩ := hz
    subst h1
    simp only [w720778, mem_union, mem_product, mem_singleton, mem_filter, mem_Icc, Prod.mk.injEq]
    by_cases hu : w188269 = 0
    · exact Or.inl ⟨by simp [hu], ht⟩
    · right
      have w713276 : (w188269 : ZMod p) ≠ 0 :=
        w190470 hu (by have := abs_le.mpr ⟨hu2, w469982⟩; omega)
      simp only [w899201, Int.cast_zero] at h2
      have h3 : (w188269 : ZMod p) * (β * t₁ + γ * t₂) = 0 := by linear_combination h2
      exact ⟨⟨⟨⟨hu1, w826580⟩, hu2, w469982⟩, trivial⟩, ht, (mul_eq_zero.mp h3).resolve_left w713276⟩
  have hA : #{u ∈ w720778 | u.1 = 0} ≤ 2 * M + 1 := by
    have := card_le_card_of_injOn (s := {u ∈ w720778 | u.1 = 0}) Prod.snd
      (t := Icc (-(M : ℤ)) M) (by
        intro u hu
        simp only [w720778, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.2) (by
        rintro ⟨u₁, w188269⟩ hu ⟨w₁, w₂⟩ hw (h : w188269 = w₂)
        simp only [w720778, coe_filter, Set.mem_ofPred_eq] at hu hw
        rw [hu.2, hw.2, h])
    rw [Int.card_Icc] at this; omega
  have hB : #{t ∈ w720778 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0} ≤ 2 * N + 1 := by
    have := card_le_card_of_injOn (s := {t ∈ w720778 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})
      Prod.fst (t := Icc (-(N : ℤ)) N) (by
        intro u hu
        simp only [w720778, coe_filter, mem_product, Set.mem_ofPred_eq] at hu
        exact hu.1.1) (by
        rintro ⟨u₁, w188269⟩ hu ⟨w₁, w₂⟩ hw (h : u₁ = w₁)
        simp only [w720778, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hu hw
        subst h
        by_contra w713276
        have hne' : w188269 - w₂ ≠ 0 := fun h' => w713276 (by rw [sub_eq_zero.mp h'])
        have hc := w190470 (p := p) hne' (by
          have := abs_le.mpr (⟨by omega, by omega⟩ : -(2 * (M : ℤ)) ≤ w188269 - w₂ ∧ w188269 - w₂ ≤ 2 * M)
          omega)
        apply hc
        have h3 : γ * ((w188269 - w₂ : ℤ) : ZMod p) = 0 := by
          push_cast; linear_combination hu.2 - hw.2
        exact (mul_eq_zero.mp h3).resolve_left hγ)
    rw [Int.card_Icc] at this; omega
  calc #{z ∈ w720778 ×ˢ w720778 | z.1.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0}
      ≤ #(({((0 : ℤ), (0 : ℤ))} ×ˢ w720778) ∪
        ({u ∈ w720778 | u.1 = 0} ×ˢ {t ∈ w720778 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0})) :=
        card_le_card hsub
    _ ≤ #({((0 : ℤ), (0 : ℤ))} ×ˢ w720778) +
        #({u ∈ w720778 | u.1 = 0} ×ˢ {t ∈ w720778 | β * (t.1 : ZMod p) + γ * (t.2 : ZMod p) = 0}) :=
        card_union_le _ _
    _ ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
        rw [card_product, card_singleton, one_mul, w434634, card_product]
        have := Nat.mul_le_mul hA hB
        nlinarith

private lemma w771495 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (N M : ℕ) (hMp : 2 * M < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.2.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} ≤ 2 * ((2 * N + 1) * (2 * M + 1)) := by
  refine le_trans (card_le_card_of_injOn Prod.swap ?_ ?_) (w936477 p α β γ hγ N M hMp)
  · intro z hz
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hz ⊢
    exact ⟨⟨hz.1.2, hz.1.1⟩, hz.2.1, by rw [w021760]; exact hz.2.2⟩
  · intro z _ w _ h
    exact Prod.swap_injective h

private lemma w497168 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (N M : ℕ) (w291740 : N < p) :
    #{z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
      z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ w899201 α β γ z.1 z.2 = 0} ≤
    #{z ∈ ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        ({a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M) |
        (z.1.2 : ZMod p) / (z.1.1 : ZMod p) = (z.2.2 : ZMod p) / (z.2.1 : ZMod p)} := by
  set S := {a ∈ Icc (-(N : ℤ)) N | a ≠ 0} ×ˢ Icc (-(M : ℤ)) M
  set σ : ℤ × ℤ → ZMod p := fun u => (u.2 : ZMod p) / (u.1 : ZMod p) with hσ
  have hsub : {z ∈ (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) ×ˢ
        (Icc (-(N : ℤ)) N ×ˢ Icc (-(M : ℤ)) M) |
        z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ w899201 α β γ z.1 z.2 = 0} ⊆
      {z ∈ S ×ˢ S | σ z.1 = w892601 α β γ (σ z.2)} := by
    rintro ⟨⟨u₁, w188269⟩, ⟨t₁, t₂⟩⟩ hz
    simp only [mem_filter, mem_product, mem_Icc] at hz
    obtain ⟨⟨⟨hu1, hu2⟩, w038255, w342257⟩, h1, h2, h3⟩ := hz
    simp only [S, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨hu1, h1⟩, hu2⟩, ⟨w038255, h2⟩, w342257⟩, ?_⟩
    have hx : (u₁ : ZMod p) ≠ 0 :=
      w190470 h1 (by have := abs_le.mpr hu1; omega)
    have hy : (t₁ : ZMod p) ≠ 0 :=
      w190470 h2 (by have := abs_le.mpr w038255; omega)
    exact w161184 hd hx hy h3
  have h2 := w223553 S S σ (fun t => w892601 α β γ (σ t))
  have h3 : #{z ∈ S ×ˢ S | w892601 α β γ (σ z.1) = w892601 α β γ (σ z.2)} =
      #{z ∈ S ×ˢ S | σ z.1 = σ z.2} := by
    congr 1
    exact filter_congr fun z _ => (w535713 hγ hd).eq_iff
  have h4 := card_le_card hsub
  change _ ≤ #{z ∈ S ×ˢ S | σ z.1 = σ z.2}
  omega

private lemma w422592 (a b P : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (w523364 : 4 * b < P) :
    2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) + 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) +
      (4 * (2 * a) * (2 * b) / P + 1) *
        (8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2) ≤
      10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 := by
  have hb : 1 ≤ b := ha.trans hab
  have hP : 0 < P := by linarith
  have w812807 : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  have hale : a ≤ a * b := le_mul_of_one_le_right (by linarith) hb
  have w445363 : b ≤ a * b := le_mul_of_one_le_left (by linarith) ha
  have w824370 : a * a ≤ a * b := mul_le_mul_of_nonneg_left hab (by linarith)
  have w064753 : 0 ≤ log a := log_nonneg ha
  have w203211 : log (2 * a) = log 2 + log a := log_mul two_ne_zero (by linarith)
  have w667311 : log 2 < 1 := by have := log_two_lt_d9; linarith
  have w437485 : 0 < log 2 := log_pos one_lt_two
  have w262360 : 0 ≤ 1 + log (2 * a) := by rw [w203211]; linarith
  have w831488 : 1 + log (2 * a) ≤ 2 * (1 + log a) := by rw [w203211]; linarith
  have hL2 : (1 + log (2 * a)) ^ 2 ≤ 4 * (1 + log a) ^ 2 := by
    have := pow_le_pow_left₀ w262360 w831488 2
    linarith [show (2 * (1 + log a)) ^ 2 = 4 * (1 + log a) ^ 2 by ring]
  have w788689 : 1 ≤ (1 + log a) ^ 2 := one_le_pow₀ (by linarith)
  have hY : a * b ≤ a * b * (1 + log a) ^ 2 := le_mul_of_one_le_right (by linarith) w788689
  have w887381 : a * b * (1 + log (2 * a)) ^ 2 ≤ a * b * (4 * (1 + log a) ^ 2) :=
    mul_le_mul_of_nonneg_left hL2 (by linarith)
  have e1 : 2 * ((2 * (2 * a) + 1) * (2 * (2 * b) + 1)) = 32 * (a * b) + 8 * a + 8 * b + 2 := by
    ring
  have e2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 =
      32 * (a * b * (1 + log (2 * a)) ^ 2) + 16 * (a * a) + 8 * a + 1 := by ring
  have t2 : 8 * (2 * a * (2 * b) * (1 + log (2 * a)) ^ 2) + (2 * (2 * a) + 1) ^ 2 ≤
      153 * (a * b * (1 + log a) ^ 2) := by
    rw [e2]; nlinarith
  have hX : 0 ≤ a * b / P := by positivity
  have w398280 : 4 * (2 * a) * (2 * b) / P = 16 * (a * b / P) := by ring
  have w823203 := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 16 * (a * b / P) + 1)
  have hXY : 0 ≤ a * b / P * (a * b * (1 + log a) ^ 2) := by positivity
  rw [w398280, e1]
  have w694113 : 10 ^ 5 * (1 + a * b / P) * (a * b) * (1 + log a) ^ 2 =
      10 ^ 5 * (a * b * (1 + log a) ^ 2) + 10 ^ 5 * (a * b / P * (a * b * (1 + log a) ^ 2)) := by
    ring
  have w033666 : (16 * (a * b / P) + 1) * (153 * (a * b * (1 + log a) ^ 2)) =
      2448 * (a * b / P * (a * b * (1 + log a) ^ 2)) + 153 * (a * b * (1 + log a) ^ 2) := by ring
  rw [w694113]
  linarith

private lemma w638672 (p : ℕ) [Fact p.Prime] (α β γ : ZMod p) (hγ : γ ≠ 0)
    (hd : α * γ - β ^ 2 ≠ 0) (A B : ℕ) (hA : 1 ≤ A) (hAB : A ≤ B) (w790301 : 4 * B < p) :
    (#{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ))
        ×ˢ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        w899201 α β γ z.1 z.2 = 0} : ℝ) ≤
      10 ^ 5 * (1 + A * B / p) * (A * B) * (1 + log A) ^ 2 := by
  set w720778 := Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
    Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)
  have hsplit : {z ∈ w720778 ×ˢ w720778 | w899201 α β γ z.1 z.2 = 0} ⊆
      ({z ∈ w720778 ×ˢ w720778 | z.1.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} ∪
        {z ∈ w720778 ×ˢ w720778 | z.2.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0}) ∪
        {z ∈ w720778 ×ˢ w720778 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ w899201 α β γ z.1 z.2 = 0} := by
    intro z hz
    simp only [mem_filter, mem_union] at hz ⊢
    by_cases h1 : z.1.1 = 0
    · exact Or.inl (Or.inl ⟨hz.1, h1, hz.2⟩)
    by_cases h2 : z.2.1 = 0
    · exact Or.inl (Or.inr ⟨hz.1, h2, hz.2⟩)
    exact Or.inr ⟨hz.1, h1, h2, hz.2⟩
  have hcard := (card_le_card hsplit).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have w239323 := w936477 p α β γ hγ (2 * A) (2 * B) (by omega)
  have w982678 := w771495 p α β γ hγ (2 * A) (2 * B) (by omega)
  have w528673 := w497168 p α β γ hγ hd (2 * A) (2 * B) (by omega)
  have hE := w440419 p (2 * A) (2 * B) (by omega)
  have w929975 : ((2 * A : ℕ) : ℝ) = 2 * (A : ℝ) := by push_cast; ring
  have w010438 : ((2 * B : ℕ) : ℝ) = 2 * (B : ℝ) := by push_cast; ring
  have w645411 : (#{z ∈ w720778 ×ˢ w720778 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ w899201 α β γ z.1 z.2 = 0} : ℝ) ≤
      (4 * (2 * (A : ℝ)) * (2 * (B : ℝ)) / p + 1) *
        (8 * (2 * (A : ℝ) * (2 * (B : ℝ)) * (1 + log (2 * (A : ℝ))) ^ 2) +
          (2 * (2 * (A : ℝ)) + 1) ^ 2) := by
    have := (Nat.cast_le (α := ℝ)).mpr w528673 |>.trans hE
    rw [w929975, w010438] at this
    exact this
  have w342746 : (#{z ∈ w720778 ×ˢ w720778 | z.1.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr w239323
    push_cast at this ⊢
    exact this
  have w239821 : (#{z ∈ w720778 ×ˢ w720778 | z.2.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} : ℝ) ≤
      2 * ((2 * (2 * (A : ℝ)) + 1) * (2 * (2 * (B : ℝ)) + 1)) := by
    have := (Nat.cast_le (α := ℝ)).mpr w982678
    push_cast at this ⊢
    exact this
  have w559366 : (#{z ∈ w720778 ×ˢ w720778 | w899201 α β γ z.1 z.2 = 0} : ℝ) ≤
      #{z ∈ w720778 ×ˢ w720778 | z.1.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} +
      #{z ∈ w720778 ×ˢ w720778 | z.2.1 = 0 ∧ w899201 α β γ z.1 z.2 = 0} +
      #{z ∈ w720778 ×ˢ w720778 | z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 ∧ w899201 α β γ z.1 z.2 = 0} := by
    exact_mod_cast hcard
  have := w422592 A B p (by exact_mod_cast hA) (by exact_mod_cast hAB) (by exact_mod_cast w790301)
  linarith

private lemma w359055 {p : ℕ} (x y : ZMod p) :
    (![x, y] : Fin 2 → ZMod p) = x • ![1, 0] + y • ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma w065772 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y : ZMod p) :
    Q ![x, y] = Q ![1, 0] * x ^ 2 + QuadraticMap.polar Q ![1, 0] ![0, 1] * x * y +
      Q ![0, 1] * y ^ 2 := by
  have w081924 : ∀ v w, Q (v + w) = Q v + Q w + QuadraticMap.polar Q v w := fun v w => by
    simp only [QuadraticMap.polar]; ring
  rw [w359055, w081924, QuadraticMap.map_smul, QuadraticMap.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]; ring

private lemma w491629 {p : ℕ} (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (x y x' y' : ZMod p) :
    QuadraticMap.polar Q ![x, y] ![x', y'] = 2 * Q ![1, 0] * x * x' +
      QuadraticMap.polar Q ![1, 0] ![0, 1] * (x * y' + y * x') + 2 * Q ![0, 1] * y * y' := by
  rw [w359055 x y, w359055 x' y']
  simp only [QuadraticMap.polar_add_left, QuadraticMap.polar_add_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
    smul_eq_mul, nsmul_eq_mul]
  rw [QuadraticMap.polar_comm (⇑Q) ![0, 1] ![1, 0]]
  push_cast; ring

private lemma v435631 {p : ℕ} [Fact p.Prime]
    (Q : QuadraticForm (ZMod p) (Fin 2 → ZMod p))
    (hnd : ∀ v, (∀ u, QuadraticMap.polar Q v u = 0) → v = 0) (hc : Q ![0, 1] ≠ 0)
    (w185156 : (2 : ZMod p) ≠ 0) :
    2 * Q ![1, 0] * (2 * Q ![0, 1]) - QuadraticMap.polar Q ![1, 0] ![0, 1] ^ 2 ≠ 0 := by
  intro hdisc
  have w573381 := hnd ![2 * Q ![0, 1], -QuadraticMap.polar Q ![1, 0] ![0, 1]] (fun u => by
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, w491629]
    linear_combination (u 0) * hdisc)
  have h0 := congrFun w573381 0
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
  exact mul_ne_zero w185156 hc h0

theorem w915053 : w760418 := by
  intro p _ Q A B s hnd hc hA hAB w790301
  have w185156 : (2 : ZMod p) ≠ 0 := by
    have := w190470 (p := p) (x := 2) two_ne_zero
      (by rw [abs_two]; exact_mod_cast (by omega : 2 < p))
    simpa using this
  have hγ : 2 * Q ![0, 1] ≠ 0 := mul_ne_zero w185156 hc
  have hd := v435631 Q hnd hc w185156
  set w720778 := Icc (-(A : ℤ)) A ×ˢ Icc (-(B : ℤ)) B with w009152
  have hs : ((s : ℤ) : ZMod p) ≠ 0 := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  have h1 := w223553 w720778 w720778
    (fun v : ℤ × ℤ => Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
    (fun v : ℤ × ℤ => ((s : ℤ) : ZMod p) * Q ![(v.1 : ZMod p), (v.2 : ZMod p)])
  have w860464 : #{z ∈ w720778 ×ˢ w720778 | ((s : ℤ) : ZMod p) * Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} =
      #{z ∈ w720778 ×ˢ w720778 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    congr 1
    exact filter_congr fun z _ => mul_right_inj' hs
  have h2 : #{z ∈ w720778 ×ˢ w720778 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) ×ˢ
          (Icc (-((2 * A : ℕ) : ℤ)) ((2 * A : ℕ) : ℤ) ×ˢ
          Icc (-((2 * B : ℕ) : ℤ)) ((2 * B : ℕ) : ℤ)) |
        w899201 (2 * Q ![1, 0]) (QuadraticMap.polar Q ![1, 0] ![0, 1]) (2 * Q ![0, 1])
          z.1 z.2 = 0} := by
    refine card_le_card_of_injOn
      (fun z => ((z.1.1 - z.2.1, z.1.2 - z.2.2), (z.1.1 + z.2.1, z.1.2 + z.2.2))) ?_ ?_
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ hz
      simp only [w720778, coe_filter, mem_product, mem_Icc, Set.mem_ofPred_eq] at hz ⊢
      obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, w911673⟩, h7, w376869⟩, h⟩ := hz
      push_cast
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, ⟨by omega, by omega⟩, by omega,
        by omega⟩, ?_⟩
      rw [w065772 Q (v₁ : ZMod p) v₂, w065772 Q (w₁ : ZMod p) w₂] at h
      simp only [w899201]
      push_cast
      linear_combination 2 * h
    · rintro ⟨⟨v₁, v₂⟩, ⟨w₁, w₂⟩⟩ _ ⟨⟨v₁', v₂'⟩, ⟨w₁', w₂'⟩⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
      simp only [Prod.mk.injEq]
      omega
  have h3 := w638672 p _ _ _ hγ hd A B hA hAB w790301
  have h4 : #{z ∈ w720778 ×ˢ w720778 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
      ((s : ℤ) : ZMod p) * Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} ≤
      #{z ∈ w720778 ×ˢ w720778 | Q ![(z.1.1 : ZMod p), (z.1.2 : ZMod p)] =
        Q ![(z.2.1 : ZMod p), (z.2.2 : ZMod p)]} := by
    rw [w860464] at h1; omega
  exact (Nat.cast_le.mpr (h4.trans h2)).trans h3

end w387988
