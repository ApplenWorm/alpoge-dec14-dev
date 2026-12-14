module

public import P.M41166
public import P.M95182
public import P.M07785
public import P.M33033
public import P.M69180

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865 w903466

variable {A : v746865} (d : v622112 A)

theorem w368511 {y : A.M.F} {R N : ℕ} (hN : 0 < N) (h : w904492.w327685 y R) : w510657 y (N : ℝ)⁻¹ R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun a => ?_, h2, fun a ha => ?_⟩
  · have e : a / (N : ℝ)⁻¹ = a * N := by rw [div_inv_eq_mul]
    rw [e]
    have c1 : a * N ≤ (⌈a * N⌉ : ℝ) := Int.le_ceil _
    have c2 : ⌈a * (N : ℝ)⌉ ≤ ⌈a⌉ * (N : ℤ) := Int.ceil_le.mpr (by
      push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil a) hN'.le)
    have w895170 : (⌈a * (N : ℝ)⌉ : ℝ) ≤ (⌈a⌉ : ℝ) * N := by exact_mod_cast c2
    have hab : a ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := by
      calc a = (N : ℝ)⁻¹ * (a * N) := by field_simp
        _ ≤ (N : ℝ)⁻¹ * ⌈a * N⌉ := mul_le_mul_of_nonneg_left c1 (inv_nonneg.mpr hN'.le)
    have hb : (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (⌈a⌉ : ℝ) := by
      calc (N : ℝ)⁻¹ * ⌈a * N⌉ ≤ (N : ℝ)⁻¹ * ((⌈a⌉ : ℝ) * N) :=
            mul_le_mul_of_nonneg_left w895170 (inv_nonneg.mpr hN'.le)
        _ = ⌈a⌉ := by field_simp
    have hc : ⌈(N : ℝ)⁻¹ * ⌈a * N⌉⌉ = ⌈a⌉ :=
      le_antisymm (Int.ceil_le.mpr hb) (Int.ceil_mono hab)
    rw [h1 a, h1 ((N : ℝ)⁻¹ * ⌈a * N⌉), hc]
  · rw [h1 a]
    have hlt : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.mpr (by exact_mod_cast ha)
    have hle : ((R : ℝ) + 1) ≤ (⌈a⌉ : ℝ) := by
      have : (R : ℤ) + 1 ≤ ⌈a⌉ := hlt
      exact_mod_cast this
    apply le_antisymm _ bot_le
    calc y.step (⌈a⌉ : ℝ) ≤ y.step ((R : ℝ) + 1) := y.anti hle
      _ = ⊥ := h3

theorem w464869 {B : ℕ} [NeZero B] {I : Fin B → Finset v642603}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) (ν : v001272 A) (c : Nat.Primes → Fin B) {a : ℝ}
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
    (size_le : ∀ i, w010284.size ν c i ≤ a) {C : ℝ} (hC : 18 * 96 + 33 ≤ C)
    {y : A.M.F} {R : ℕ} (w971534 : A.w152852 y) (w113729 : ∀ N : ℕ, 0 < N → w510657 y (N : ℝ)⁻¹ R)
    (w829029 : w225675 y.w219048 ≤ R) :
    -d.w664959 ν y ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * w225675 y.w219048 +
      C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.pos B
  obtain ⟨w117257, w848209, w195375, w850534, w117570⟩ := w765330 hB1
  have ha0 : 0 ≤ a := le_trans (w010284.w065116 ν c ⟨0, NeZero.pos B⟩) (size_le _)
  have w143865 : 0 ≤ w225675 y.w219048 := dist_nonneg
  have w221876 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have w203211 : Real.log 2 ≤ Real.log (2 + R * B * a) :=
    Real.log_le_log (by norm_num) (by have h0 : 0 ≤ (R : ℝ) * B * a := (by positivity); linarith)
  have w667311 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hℓ : (1 / 2 : ℝ) ≤ Real.log (2 + R * B * a) := le_trans w667311 w203211
  have w740289 : -d.w664959 ν y ≤ B * a * w225675 y.w219048 := by
    have := w010284.w481556 d ν c size_le Finset.univ w971534
    rwa [w010284.w291344] at this
  have w857782 : 0 ≤ 5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * w225675 y.w219048 := by positivity
  have w819175 : (0 : ℝ) ≤ C := by linarith
  by_cases w869464 : a ≤ 1 ∨ R = 0
  · have h1 : (B : ℝ) * a * w225675 y.w219048 ≤ B * R := by
      rcases w869464 with h | h
      · have : a * w225675 y.w219048 ≤ 1 * R := mul_le_mul h w829029 w143865 (by norm_num)
        have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
        linarith
      · have : w225675 y.w219048 ≤ 0 := by rw [h] at w829029; simpa using w829029
        have : w225675 y.w219048 = 0 := le_antisymm this w143865
        rw [this, h]; simp
    have h2 : (B : ℝ) * R ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := mul_le_mul_of_nonneg_right w117570 w221876
    have h3 : (B : ℝ) ^ (3 / 2 : ℝ) * R ≤ C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R := by positivity
      have : (1 : ℝ) ≤ C * Real.log (2 + R * B * a) := by
        have := mul_le_mul (show (1761 : ℝ) ≤ C by linarith) hℓ (by norm_num) w819175
        linarith
      have := mul_le_mul_of_nonneg_left this hp
      linarith
    linarith
  · push_neg at w869464
    obtain ⟨w350689, w941112⟩ := w869464
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w941112
    have ha : 0 < a := by linarith
    set β := (B : ℝ) ^ (3 / 4 : ℝ) with w499597
    set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊ with w902749
    have w727727 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
    have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    set δ := (N : ℝ)⁻¹ with w930953
    have hδ : 0 < δ := inv_pos.mpr hN'
    have w197401 : ((R * N : ℕ) : ℝ) * δ = R := by rw [w930953]; push_cast; field_simp
    have hr1 : (1 : ℝ) ≤ ((R * N : ℕ) : ℝ) := by
      have : 1 ≤ R * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero w941112 hN.ne')
      exact_mod_cast this
    have hr : δ ≤ ((R * N : ℕ) : ℝ) * δ := le_mul_of_one_le_left hδ.le hr1
    set ϱ := w225675 y.w219048 + 1 / a with w409864
    have w041845 : 0 < ϱ := by positivity
    have w891735 : 1 ≤ a * ϱ := by
      rw [w409864, mul_add, mul_one_div_cancel ha.ne']
      have := mul_nonneg ha.le w143865
      linarith
    set Λ := 2 * β * a / ϱ with w629838
    have hΛ : 0 < Λ := by positivity
    set ε := 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 +
      3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ with w262948
    have w418901 : 0 ≤ Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hδ]; linarith
    have hε : 0 < ε := by
      have : 0 < 3 / 2 * Λ * (((R * N : ℕ) : ℝ) * δ) * δ := by positivity
      have : 0 ≤ 96 * (((R * N : ℕ) : ℝ) * δ) * Real.log (2 * (((R * N : ℕ) : ℝ) * δ) / δ) / 2 := by
        positivity
      linarith
    have hz : y ∈ w010284.w566519 A δ (((R * N : ℕ) : ℝ) * δ) := ⟨w971534, by rw [w197401]; exact w113729 N hN⟩
    obtain ⟨t, ht, w700477⟩ := w010284.v983619 d ν c hI fixed size_le (w829959 d le_rfl) hδ hΛ hε hr
      le_rfl hz
    have w508098 : β ^ 2 = (B : ℝ) * √(B : ℝ) := by rw [w117257, w848209]
    have hch := w803424 w195375 w508098 (Nat.cast_nonneg B) ha w041845 hε.le rfl ht
    have w919011 : w225675 y.w219048 ^ 2 ≤ ϱ ^ 2 := by
      have : w225675 y.w219048 ≤ ϱ := by
        have h0 : 0 < 1 / a := (by positivity)
        rw [w409864]; linarith
      exact pow_le_pow_left₀ w143865 this 2
    have w498962 : Λ / 2 * w225675 y.w219048 ^ 2 ≤ Λ / 2 * ϱ ^ 2 := mul_le_mul_of_nonneg_left w919011 (by positivity)
    have w316566 : ε ≤ 192 * R * Real.log (2 + R * B * a) + 3 / 2 * R := by
      have e1 : 2 * (R : ℝ) / δ = 2 * R * N := by
        rw [w930953, div_inv_eq_mul]
      have hm := w688773 hR1 hB1 w350689.le
      have w009943 : Λ * δ ≤ 1 := by
        rw [w629838, w930953, div_mul_eq_mul_div, div_le_one (by positivity)]
        have h1 : 2 * β * a ≤ 2 * B * a := by
          have := mul_le_mul_of_nonneg_right w850534 ha.le
          linarith
        have h2 : 2 * (B : ℝ) * a ≤ 2 * B * a ^ 2 * ϱ := by
          have : 2 * (B : ℝ) * a * 1 ≤ 2 * B * a * (a * ϱ) := mul_le_mul_of_nonneg_left w891735 (by positivity)
          linarith
        have h3 : 2 * (B : ℝ) * a ^ 2 * ϱ ≤ N * ϱ := mul_le_mul_of_nonneg_right w727727 w041845.le
        calc 2 * β * a * (N : ℝ)⁻¹ ≤ (N * ϱ) * (N : ℝ)⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hN'.le)
          _ = ϱ := by field_simp
      rw [w262948, w197401, e1]
      have : 3 / 2 * Λ * R * δ ≤ 3 / 2 * R := by
        have := mul_le_mul_of_nonneg_left w009943 (by positivity : (0 : ℝ) ≤ 3 / 2 * R)
        linarith
      have : 96 * (R : ℝ) * Real.log (2 * R * N) / 2 ≤ 192 * R * Real.log (2 + R * B * a) := by
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ 48 * R)
        linarith
      linarith
    have hsum : -d.w664959 ν y ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by linarith
    have w213400 : 3 * β * a * ϱ = 3 * β * a * w225675 y.w219048 + 3 * β := by
      rw [w409864]; field_simp
    have w668084 : 3 * β ≤ 3 * β ^ 2 * R := by
      have e1 : β * 1 ≤ β * β := mul_le_mul_of_nonneg_left w195375 (by linarith)
      have e2 : β ^ 2 * 1 ≤ β ^ 2 * R := mul_le_mul_of_nonneg_left hR1 (sq_nonneg _)
      have w694113 : β ^ 2 = β * β := sq β
      linarith [e1, e2, w694113]
    have w814361 : 0 ≤ β ^ 2 := sq_nonneg β
    have w004267 : 9 * β ^ 2 * ε ≤ 9 * β ^ 2 * (192 * R * Real.log (2 + R * B * a) + 3 / 2 * R) :=
      mul_le_mul_of_nonneg_left w316566 (by positivity)
    have hfin : -d.w664959 ν y ≤ 3 * β * a * w225675 y.w219048 + 1761 * β ^ 2 * R * Real.log (2 + R * B * a) := by
      have : 33 / 2 * β ^ 2 * R ≤ 33 * β ^ 2 * R * Real.log (2 + R * B * a) := by
        have hp : 0 ≤ β ^ 2 * R := by positivity
        have := mul_le_mul_of_nonneg_left hℓ hp
        linarith
      linarith
    rw [w117257] at hfin
    have hp : 0 ≤ (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a) := by
      have : 0 ≤ Real.log (2 + R * B * a) := by linarith
      positivity
    have h5 : 3 * β * a * w225675 y.w219048 ≤ 5 * β * a * w225675 y.w219048 := by
      have : 0 ≤ β * a * w225675 y.w219048 := by positivity
      linarith
    have w911673 : 1761 * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) ≤
        C * ((B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R * B * a)) := mul_le_mul_of_nonneg_right (by linarith) hp
    linarith

theorem w187024 {C : ℝ} (hC : 18 * 96 + 33 ≤ C) : d.w107430 C := by
  intro B I g ν c a hI hfix hsize y R w971534 hy
  haveI : NeZero B := ⟨by rintro rfl; exact (c ⟨2, Nat.prime_two⟩).elim0⟩
  have w774790 : ∀ ℓ ∈ (w010284.move ν g⁻¹).supp, ∀ h ∈ w006465 (w253013 (I (c ℓ))),
      h • (w010284.move ν g⁻¹).n ℓ = (w010284.move ν g⁻¹).n ℓ := by
    intro ℓ hℓ h hh
    show h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ν.n ℓ
    have := hfix ℓ hℓ h hh
    calc h • (g⁻¹ • ν.n ℓ) = g⁻¹ • ((g * h * g⁻¹) • ν.n ℓ) := by
          rw [smul_smul, smul_smul]; congr 1; group
      _ = g⁻¹ • ν.n ℓ := by rw [this]
  have hsize' : ∀ i, w010284.size (w010284.move ν g⁻¹) c i ≤ a := fun i => by
    rw [w010284.w356434]; exact hsize i
  have key := w464869 d hI (w010284.move ν g⁻¹) c w774790 hsize' hC
    (y := A.tow058570.v481252 g⁻¹ y) (w971534.v481252 g⁻¹)
    (fun N hN => w010284.w124233 g⁻¹ (w368511 hN hy))
    (by rw [w010284.w225110]; exact w668174.w257955 hy)
  rw [w010284.w653658 d ν g⁻¹ w971534, w010284.w225110] at key
  exact key

end w883580.v602443
