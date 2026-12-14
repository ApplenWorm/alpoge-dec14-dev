import P.M02523

set_option autoImplicit false

noncomputable section
namespace w810138.w557246
open Matrix w810138.w527224
variable {g : ℕ}

section val
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {h : ℤ} {ζ : ℤ → F} {u : v574918 g → F}

lemma w628849 (n : ℕ) : v (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => push_cast; exact v.map_add_le ih (by simp)
lemma w725485 {ω : F} {n : ℕ} (hn : n ≠ 0) (e : ω ^ n = 1) : v ω = 1 := by
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg zero_le' hn).1 this
lemma v064514 (S : w911996 h ζ u) (n : ℤ) : ζ n ^ (8 * h.natAbs ^ 2) = 1 := by
  rw [← w348825 S, ← w528485 S n]; congr 1; push_cast; rw [sq_abs]
lemma w522322 (S : w911996 h ζ u) (h0 : h ≠ 0) (n : ℤ) : v (ζ n) = 1 :=
  w725485 v (by have := Int.natAbs_pos.2 h0; positivity) (v064514 S n)
lemma w233758 {ω : F} {n : ℕ} (hn : v (n : F) = 1) (e : ω ^ n = 1) (h1 : v (ω - 1) < 1) : ω = 1 := by
  by_contra w713276
  have n0 : n ≠ 0 := by rintro rfl; simp at hn
  have w337208 := w725485 v n0 e
  have a : ∀ i : ℕ, v (ω ^ i - 1) < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have : ω ^ (i + 1) - 1 = ω * (ω ^ i - 1) + (ω - 1) := by ring
      rw [this]
      exact v.map_add_lt (by rwa [map_mul, w337208, one_mul]) h1
  have s : ∑ i ∈ Finset.range n, ω ^ i = 0 := by
    have := geom_sum_mul ω n
    rw [e, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 w713276)
  have t : v (∑ i ∈ Finset.range n, (ω ^ i - 1)) < 1 := v.map_sum_lt one_ne_zero fun i _ => a i
  rw [Finset.sum_sub_distrib, s, zero_sub, Valuation.map_neg] at t
  simp [hn] at t
lemma w789024 (S : w911996 h ζ u) (h0 : h ≠ 0) (a n : v574918 g) : v (u (a + (2 * h) • n)) = v (u a) := by
  rw [S.w443008, map_mul, w522322 v S h0, one_mul]
lemma w975716 (S : w911996 h ζ u) (h0 : h ≠ 0) (a b c d y : v574918 g) (e : a + b + c + d + (2 : ℤ) • y = 0) :
    ∃ m : v574918 g, v 2 ^ g * (v (u a) * v (u b) * v (u c) * v (u d)) ≤
      v (u (a + y + h • m)) * v (u (b + y + h • m)) * v (u (c + y + h • m)) * v (u (d + y + h • m)) := by
  obtain ⟨m, hm⟩ := Finite.exists_max fun m : w613553 g → Fin 2 =>
    v (u (a + y + h • v229546 m)) * v (u (b + y + h • v229546 m)) * v (u (c + y + h • v229546 m)) * v (u (d + y + h • v229546 m))
  refine ⟨v229546 m, ?_⟩
  have := congrArg v (S.w404077.choose_spec a b c d y e)
  simp only [map_mul, map_pow] at this
  rw [this]
  refine v.map_sum_le fun i _ => ?_
  simp only [map_mul, w522322 v S h0, one_mul]
  exact hm i
lemma w698664 (S : w911996 h ζ u) (h0 : h ≠ 0) (a : v574918 g) : ∃ m, ∀ m', v (u (a + h • m')) ≤ v (u (a + h • m)) :=
  w372730 (fun m => v (u (a + h • m))) (N := 2) (by norm_num) fun m n => by
    have : a + h • (m + (2 : ℤ) • n) = a + h • m + (2 * h) • n := by module
    rw [this, w789024 v S h0]
lemma w060776 (S : w911996 h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) : ∃ ψ, w540363 h (fun a => v (u a)) ψ := by
  choose m hm using w698664 v S h0
  refine ⟨fun a => v (u (a + h • m a)), fun a => by rw [S.even], fun a b c d y e => ?_, hm, fun a => ⟨m a, rfl⟩⟩
  simpa [h2] using w975716 v S h0 a b c d y e
lemma w500788 (H : w070671 h u) {ψ : v574918 g → Γ} (T : w540363 h (fun a => v (u a)) ψ) (a : v574918 g) : ψ a ≠ 0 := by
  obtain ⟨m, hm⟩ := H a
  intro e
  have := T.le a m
  rw [e, le_zero_iff] at this
  exact hm (by simpa using this)
lemma w834910 {ψ : v574918 g → Γ} (T : w540363 h (fun a => v (u a)) ψ) {a : v574918 g} (ha : Top v h u a) : ψ a = v (u a) := by
  obtain ⟨m, hm⟩ := T.ex a
  exact le_antisymm (hm ▸ ha m) (T.w389279 a a 0 (by simp))

lemma w176284 (S : w911996 h ζ u) (h0 : h ≠ 0) {B : Γ} (hB : ∀ m, v (u (h • m)) ≤ B) (a : v574918 g) :
    v (2 ^ g * u a) ≤ B := by
  obtain ⟨b, hb⟩ := w372730 (fun a => v (u a)) (N := 2 * h) (by omega) (w789024 v S h0)
  rw [map_mul, map_pow]
  refine (mul_le_mul' le_rfl (hb a)).trans ?_
  by_cases z : v (u b) = 0
  · simp [z]
  obtain ⟨m, hm⟩ := w975716 v S h0 b b b (-b) (-b) (by module)
  rw [add_neg_cancel, zero_add, S.even] at hm
  have h1 : v 2 ^ g * v (u b) ^ 3 * v (u b) ≤ B ^ 3 * v (u b) := by
    refine le_trans (le_of_eq ?_) (hm.trans ((mul_le_mul' (mul_le_mul' (mul_le_mul' (hB m) (hB m)) (hB m)) (hb _)).trans
      (le_of_eq ?_)))
    · rw [pow_three]; ac_rfl
    · rw [pow_three]; ac_rfl
  have h2 := le_of_mul_le_mul_right h1 (zero_lt_iff.2 z)
  have h3 : v 2 ^ g ≤ 1 := pow_le_one' (by simpa using w628849 v 2) g
  refine (pow_le_pow_iff_left₀ zero_le' zero_le' (n := 3) (by norm_num)).1 (le_trans ?_ h2)
  rw [mul_pow]
  refine mul_le_mul' ?_ le_rfl
  rw [pow_three]
  exact mul_le_of_le_one_right' (mul_le_one' h3 h3)
lemma w250687 (S : w911996 h ζ u) (h0 : h ≠ 0) (h2 : v 2 = 1) (hB : ∀ m, v (u (h • m)) ≤ 1) (a : v574918 g) :
    v (u a) ≤ 1 := by simpa [h2] using w176284 v S h0 hB a
lemma v950772 (S : w911996 h ζ u) (h0 : h ≠ 0) (R : Subring F) (hR : ∀ m, u (h • m) ∈ R) (a : v574918 g) :
    IsIntegral R (2 ^ g * u a) := by
  have := iInf_valuationSubring_superset (s := (R : Set F))
  rw [Subring.closure_eq] at this
  have m : 2 ^ g * u a ∈ (integralClosure R F).toSubring := by
    rw [← this, Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact (V.valuation_le_one_iff _).1
      (w176284 V.valuation S h0 (fun m => (V.valuation_le_one_iff _).2 (hV (hR m))) a)
  exact m

variable {l : ℤ}
lemma v814383 (S : w911996 (2 * l) ζ u) (H : w070671 (2 * l) u) (hl : Odd l) (h2 : v 2 = 1) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, u (l • c) ≠ 0 → ∃ n : ℤ, v (u (l • c)) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, Top v (2 * l) u a → u a ≠ 0 ∧ ∃ k : ℤ, v (u a) ^ (D * e) = t ^ k := by
  have h0 : 2 * l ≠ 0 := by obtain ⟨k, hk⟩ := hl; omega
  obtain ⟨ψ, T⟩ := w060776 v S h0 h2
  have hψ := w500788 v H T
  obtain ⟨D, hD, hp⟩ := T.v814383 hl hψ ht e fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]
    refine hc _ fun z => hψ (l • c) ?_
    rw [← hm, z, map_zero]
  refine ⟨D, hD, fun a ha => ?_⟩
  have := w834910 v T ha
  refine ⟨fun z => hψ a (by rw [this, z, map_zero]), ?_⟩
  rw [← this]; exact hp a
lemma w096066 (S : w911996 (2 * l) ζ u) (H : w070671 (2 * l) u) (hl : l ≠ 0) (h2 : v 2 = 1) (G : w767388 v l u) (a : v574918 g) :
    v (u a) ≤ 1 ∧ ∃ m, v (u (a + (2 * l) • m)) = 1 := by
  obtain ⟨ψ, T⟩ := w060776 v S (by omega) h2
  have := T.v392561 hl (w500788 v H T) (fun c => by
    obtain ⟨m, hm⟩ := T.ex (l • c)
    obtain ⟨m', hm'⟩ := (G c).2
    refine le_antisymm ?_ (hm' ▸ T.le _ m')
    have e1 : l • c + (2 * l) • m = l • (c + (2 : ℤ) • m) := by module
    simp only [e1] at hm
    rw [← hm]; exact (G _).1) a
  exact ⟨this ▸ T.w389279 a a 0 (by simp), this ▸ T.ex a⟩

lemma w021514 (x : v.valuationSubring) : IsLocalRing.residue v.valuationSubring x = 0 ↔ v (x : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm

lemma w774972 (L : ℕ) (hL : Odd L) (S : w911996 (2 * L) ζ u) (H : w070671 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : v785893 L ζ) (G : w767388 v L u) {A B : v460876 g ℤ} (hA : w217070 32 A 1) (hB : w217070 32 B 1) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : w217070 L A B := by
  have w763331 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  have ga := w096066 v S H w763331 h2 G
  let ζ' : ℤ → v.valuationSubring := fun n => ⟨ζ n, (w522322 v S (by omega) n).le⟩
  let u' : v574918 g → v.valuationSubring := fun a => ⟨u a, (ga a).1⟩
  have S' : w911996 (2 * L) ζ' u' := w826934 v.valuationSubring.subtype Subtype.val_injective S
  let r := IsLocalRing.residue v.valuationSubring
  refine w755438 L hL (w779218 S' r) (fun a => ?_) ?_ (fun n hn => hP n ?_) hA hB (κ := r ⟨κ, hκ⟩) fun a => ?_
  · obtain ⟨m, hm⟩ := (ga a).2
    exact ⟨m, fun z => ((w021514 v _).1 z).ne hm⟩
  · intro z
    have : r 2 = 0 := by rw [map_ofNat]; exact z
    exact ((w021514 v _).1 this).ne h2
  · refine w233758 v hl ?_ ((w021514 v (ζ' _ - 1)).1 (by rw [map_sub, map_one]; exact sub_eq_zero.2 hn))
    rw [← w348825 S, ← w528485 S n]; congr 1; ring
  · rw [← sub_eq_zero, ← map_mul, ← map_sub]
    exact (w021514 v _).2 (e a)
lemma w302595 {N : ℕ} {A B : v460876 g ℤ} (H : w217070 N A (-B)) : w217070 N (-A) B := fun i j => by
  have := (H i j).neg_right
  simp only [Matrix.sub_apply, Matrix.neg_apply] at this ⊢
  convert this using 1; ring
lemma w274759 {N : ℕ} {A B : v460876 g ℤ} (H : w217070 N (-A) B) : w217070 N A (-B) := by
  simpa using w302595 (A := -A) (B := -B) (by simpa using H)
lemma v456095 (L : ℕ) (hL : Odd L) (S : w911996 (2 * L) ζ u) (H : w070671 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : v785893 L ζ) (G : w767388 v L u) {A B : v460876 g ℤ} (hA : w217070 32 A 1 ∨ w217070 32 A (-1))
    (hB : w217070 32 B 1 ∨ w217070 32 B (-1)) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (u (A *ᵥ a) - κ * u (B *ᵥ a)) < 1) : w217070 L A B ∨ w217070 L A (-B) := by
  have n : ∀ (A : v460876 g ℤ) a, u (-A *ᵥ a) = u (A *ᵥ a) := fun A a => by rw [neg_mulVec, S.even]
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact .inl (w774972 v L hL S H h2 hl hP G hA hB hκ e)
  · exact .inr (w774972 v L hL S H h2 hl hP G hA (w302595 hB) hκ fun a => by rw [n]; exact e a)
  · exact .inr (w274759 (w774972 v L hL S H h2 hl hP G (w302595 hA) hB hκ fun a => by rw [n]; exact e a))
  · have := w274759 (w774972 v L hL S H h2 hl hP G (w302595 hA) (w302595 hB) hκ fun a => by rw [n, n]; exact e a)
    exact .inl (by simpa using this)
end val

lemma v447657 {h : ℤ} {ζ : ℤ → ℂ} {u : v574918 g → ℂ} (S : w911996 h ζ u) (h0 : h ≠ 0) {B : ℝ}
    (hB : ∀ m, ‖u (h • m)‖ ≤ B) (a : v574918 g) : ‖u a‖ ≤ 2 ^ g * B := by
  have nz : ∀ n, ‖ζ n‖ = 1 := fun n =>
    Complex.norm_eq_one_of_pow_eq_one (v064514 S n) (by have := Int.natAbs_pos.2 h0; positivity)
  obtain ⟨b, hb⟩ := w372730 (fun a => ‖u a‖) (N := 2 * h) (by omega) fun a n => by rw [S.w443008, norm_mul, nz, one_mul]
  refine (hb a).trans ?_
  have w858269 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  rcases (norm_nonneg (u b)).eq_or_lt with z | z
  · rw [← z]; positivity
  have R := congrArg norm (S.w404077.choose_spec b b b (-b) (-b) (by module))
  simp only [add_neg_cancel, zero_add, S.even, norm_mul, norm_pow, Complex.norm_ofNat] at R
  have h1 : 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) ≤ (2 ^ g * 2 ^ g) * (B * B * B * ‖u b‖) := by
    rw [R]
    refine (norm_sum_le_of_le (n := fun _ => B * B * B * ‖u b‖) _ fun m _ => ?_).trans (le_of_eq ?_)
    · simp only [norm_mul, nz, one_mul]
      have := hB (v229546 m)
      have := hb (-b + -b + h • v229546 m)
      gcongr
    · simp [pow_add]
  have p : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
  have h2 : ‖u b‖ ^ 3 ≤ 2 ^ g * B ^ 3 := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (zero_lt_one.trans_le p) z)
    calc _ = 2 ^ g * (‖u b‖ * ‖u b‖ * ‖u b‖ * ‖u b‖) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  refine (pow_le_pow_iff_left₀ z.le (by positivity) (n := 3) (by norm_num)).1 (h2.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ p (by norm_num)) (by positivity)

end w810138.w557246
