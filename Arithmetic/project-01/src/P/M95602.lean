import P.M07346

set_option autoImplicit false
noncomputable section
namespace w810138.w645496.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem up {x y : ℝ} {a : ℕ} (hx : 2 ≤ x) (h0 : 0 ≤ y) (h : y ≤ x ^ a) (c : ℕ) :
    (y + 2) ^ c ≤ x ^ ((a + 2) * c) := by
  rw [pow_mul, pow_add]
  have := one_le_pow₀ (n := a) (one_le_two.trans hx)
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_two hx 2) (zero_le_one.trans this)
  exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem v655071 {ι α : Type} [Fintype ι] [Nonempty α] (P : ℕ) (Φ : (ι → ℤ) → α → Prop)
    (h : ∀ d p q, Φ d p → Φ d q → p = q) : ∃ S : Finset α, S.card ≤ (2 * P + 1) ^ Fintype.card ι ∧
      ∀ d p, (∀ i, |(d i : ℝ)| ≤ P) → Φ d p → p ∈ S := by
  classical
  refine ⟨(Fintype.piFinset fun _ => Finset.Icc (-P : ℤ) P).image fun d => Classical.epsilon (Φ d),
    Finset.card_image_le.trans (le_of_eq ?_), fun d p h1 h2 => Finset.mem_image.2 ⟨d,
      Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h1 i)),
      h d _ _ (Classical.epsilon_spec ⟨p, h2⟩) h2⟩⟩
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc]
  congr 1
  omega

theorem w481399 (h1 : v804937) (h3 : w556393) (h4 : w129794) (d1 : w514288) (w020316 : w230523.w749787) (w393090 : w167404) {c : ℝ} (hc : 0 < c) :
    ∃ a : ℕ, ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → v354052 c τ → w496948 𝔫 τ → v699124 (v512875 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), w496948 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, w238469 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ w398963 𝔷) ∧ v699124 (v512875 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, H⟩ := w393090 g c hc
  obtain ⟨b, Z⟩ := w020316 (w613553 g)
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, w624511, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, fun 𝔫 τ X x hx r n d => ?_⟩
  obtain ⟨𝔷, w617143, w209388⟩ := w624511 (v512875 𝔫)
  have n' : w496948 (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (w442435 h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (w990276 hA.1), (w209388 _).2 fun B hB => by
      have k := (w209388 _).1 (w990276 hA.2)
      linear_combination (norm := noncomm_ring) w040329 τ * k B hB - k B hB * w040329 τ -
        w618419 k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, w747348, w583709⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * v886128 _ + v886128 _ * A = 0
      rw [← zero_sub, w660840, w851439, show v886128 (0 : v460876 g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, w238469]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (w617143 A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have w838305 : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((w617143 B).1 hB.2 A hA).symm, fun Y w223984 y2 => (w442435 h4 _ _).ge
    ⟨(s2 Y).2 w223984, (w209388 Y).2 y2⟩, w747348, w583709.trans (up w838305 (by positivity) (up w838305 (by positivity)
      (up w838305 (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem w360386 (h3 : w556393) (h5 : w311857) {𝔩 w431854 : Lie g} {τ τ' N v} (h : w496948 𝔩 τ) (h' : w496948 w431854 τ')
    (p : v547096 𝔩 N v) (p' : v547096 w431854 N v) : 𝔩 ≤ w431854 := fun A hA => (((h3 g).2.2 w431854).2.1 A).1
  (((w398963 w431854).smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne')).1
    (((h5 g 𝔩 τ h).2.2.2.2.2 N v p).2.1 _ (w990276 hA) ▸ ((h5 g w431854 τ' h').2.2.2.2.2 N v p').1 _))

theorem w749201 {γ : w467740 g} {𝔩 w431854 : Lie g} (h : w773707 (v886128 γ.1) 𝔩 w431854) {Y} (hY : Y ∈ w398963 𝔩) :
    w163463 γ.1 * Y * w163463 γ⁻¹.1 ∈ w398963 w431854 :=
  w934931 (P := (w398963 w431854).comap (LinearMap.mulRight ℝ (w163463 γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (w163463 γ.1)))
    (fun A hA => by
      have := w990276 ((h A).1 hA)
      rwa [← w973586, w229953, w229953, w351777, w351777] at this) hY

theorem w307655 (h2 : v972529) {γ : w467740 g} {𝔩 w431854 : Lie g} (h : w773707 (v886128 γ.1) 𝔩 w431854) {t τ} (hτ : τ ∈ w499241 g)
    (p : w290982 𝔩 t τ) : w290982 w431854 (γ.1 * t * γ⁻¹.1) (v089970 γ.1 τ) := by
  have w674330 : v886128 γ⁻¹.1 * v886128 γ.1 = 1 := by rw [← w231131, v135646, w545080]
  have w399631 := mul_eq_one_comm.1 w674330
  have w514551 := w009280 γ
  simp only [w773707, ← w973586] at h
  rw [w290982, w231131, w231131, w982188 h2 γ hτ]
  refine ⟨(h _).1 p.1, fun A' hA e => ?_⟩
  obtain ⟨A, rfl⟩ : ∃ A, A' = v886128 γ.1 * A * v886128 γ⁻¹.1 := ⟨v886128 γ⁻¹.1 * A' * v886128 γ.1, by
    rw [mul_assoc, mul_assoc, w399631, mul_one, ← mul_assoc, w399631, one_mul]⟩
  have := p.2 A ((h A).2 hA) (by
    simpa only [← mul_assoc, w674330, one_mul, show ∀ x, x * v886128 γ⁻¹.1 * v886128 γ.1 = x from fun x => by
      rw [mul_assoc, w674330, mul_one]] using congrArg (fun x => v886128 γ⁻¹.1 * x * v886128 γ.1) e)
  rw [w229953, w229953, w351777, w351777]
  linear_combination (norm := noncomm_ring) w163463 γ.1 * (this + w040329 τ * w514551 * toR A - toR A * w514551 * w040329 τ) *
    w163463 γ⁻¹.1

theorem v187697 (h1 : v804937) (h5 : w311857) (w754179 : w814132) {𝔫 𝔷 : Lie g} {τ D v} (h : v970510 𝔫 τ) (hz : w496948 𝔷 τ)
    (hc : ∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A)
    (hm : ∀ Y, w238469 Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ w398963 𝔷) (p : v547096 𝔷 D v) :
    (D : ℝ) • w040329 τ - v987712 (w163463 v) (w040329 τ) ∈ w398963 𝔫 := by
  obtain ⟨A, a1, a2⟩ := (h5 g 𝔫 τ h.1).2.2.2.2.1
  obtain ⟨-, q0, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨w087246, w105579, w358612, -⟩ : (∀ Y, v987712 (w163463 v) Y ∈ w398963 𝔷) ∧ (∀ Y ∈ w398963 𝔷, v987712 (w163463 v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (v987712 (w163463 v) Y * Z).trace = (Y * v987712 (w163463 v) Z).trace) ∧ _ := q D v p
  have m := hm (w040329 τ - A) (by
    have s1 : _ = _ := ((h1 g).1 τ h.1.1).2.1
    have s2 : _ = _ := w778110 h.1.2.1 a1
    rw [w238469, transpose_sub]
    linear_combination (norm := noncomm_ring) s1 - s2) fun B hB => (a2 _ (w990276 hB)).1
  have k : ∀ Z ∈ w398963 𝔷, (A * Z).trace = 0 := fun Z w512847 => w947194 (fun B hB => by
    rw [trace_mul_comm]
    refine w947194 (fun C hC => ?_) a1
    rw [← w229953, w378253, Rat.cast_eq_zero]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ B))).2 ?_
      (((w754179 g 𝔫 τ).2 h).2.1 C hC)
    rintro _ ⟨a, ha, b, -, rfl⟩
    change (B * (a * b - b * a)).trace = 0
    rw [← w395971, hc a ha B hB, sub_self, zero_mul, trace_zero]) w512847
  have := q0 _ (sub_mem (w087246 (w040329 τ)) (Submodule.smul_mem _ (D : ℝ) m)) fun Z w512847 => by
    rw [sub_mul, trace_sub, w358612, w105579 Z w512847, mul_smul_comm, smul_mul_assoc, sub_mul, smul_sub, trace_sub,
      trace_smul _ (A * Z), k Z w512847, smul_zero, sub_zero, sub_self]
  rw [sub_eq_zero.1 this, ← smul_sub, sub_sub_cancel]
  exact Submodule.smul_mem _ _ a1

theorem w823203 (h1 : v804937) (h2 : v972529) (h3 : w556393) (h4 : w129794) (h5 : w311857) (w004267 : w973823) (w754179 : w814132) (h12 : w997614)
    (w886459 : w005260) (w407511 : w672972) (w222901 : w112019) (d1 : w514288) (w020316 : w230523.w749787) (w393090 : w167404) (ta : w574342) (tb : w617873) : w561525 :=
    fun g c hc => by
  obtain ⟨a, Ha⟩ := w481399 (g := g) h1 h3 h4 d1 w020316 w393090 hc
  obtain ⟨C1, H1⟩ := ta g c hc
  obtain ⟨w171972, H2⟩ := w222901 g c hc
  obtain ⟨c', hc', w⟩ := w886459 g c hc
  obtain ⟨w534748, w478572⟩ := w407511 (w613553 g) c' hc'
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max (max C1 w171972) (max w534748 1)) (one_lt_two (α := ℝ))
  simp only [max_lt_iff] at hk
  let ι := Option ((w613553 g × w613553 g) × w613553 g × w613553 g ⊕ (w613553 g × w613553 g) × w613553 g × w613553 g ⊕ w613553 g × w613553 g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, fun τ X Y r => ?_⟩
  obtain ⟨S, S1, w649985⟩ := v655071 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : w300491 g) =>
    ∃ 𝔩, w496948 𝔩 p ∧ v547096 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      w290982 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • w040329 p - v987712 (w163463 (of fun i j => d (some (.inl (i, j))))) (w040329 τ) ∈ w398963 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, w042049, w182631, w682313⟩ ⟨w431854, w087246, w105579, w358612, -, w343697⟩
    obtain rfl := le_antisymm (w360386 h3 h5 p1 w087246 p2 w105579) (w360386 h3 h5 w087246 p1 w105579 p2)
    refine tb g 𝔩 _ q p w087246 ⟨p1.1, ((w398963 𝔩).smul_mem_iff w182631).1 ?_⟩ w358612 w042049
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem w682313 w343697)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have w214124 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w279962 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, w617143, w209388, w574720, w251368, w640571⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, w165243⟩ := ((h5 g 𝔷 τ w617143).2.2.2.1 D).1 w251368
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, w391106⟩ := a1 𝔫
  obtain ⟨-, a3, w560602⟩ := a2 _ _ w391106
  have n' := (w560602 τ' hw.1).1 ((w004267 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', w747348, w583709⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := w307655 h2 w391106 hw.1 p
  refine w649985 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, w583709⟩, p', by simpa using w251368.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := w640571.trans (pow_le_pow_right₀ x1 a.le_succ)
    have w694113 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans w694113)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 w617143 w209388 hw r' w165243 j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← w018545, ← w889865, w609482] at this
    · exact fin (w747348 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ w214124 (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := w778110 n'.2.1 (w990276 p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [w351777] at s s'
      have e : (w163463 (γ.1 * t * γ⁻¹.1))ᵀ * w814766 (v089970 γ.1 τ') =
          -(w814766 (v089970 γ.1 τ') * w163463 (γ.1 * t * γ⁻¹.1)) := by
        rw [w814766]
        linear_combination (norm := noncomm_ring) -(s * w040329 (v089970 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (w478572 _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans w694113))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (w814766 _), nonsing_inv_mul_cancel_left _ _ u,
          ← w798397, trace_neg, ← w351777, w378253, w340817, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, v135646, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, v135646, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (w814766 _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - v987712 (w163463 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [w798397, w889865, show w163463 (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (w163463 γ.1)
      (w163463 γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, w018545, transpose_transpose,
      w982188 h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine w749201 w391106 ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (v187697 h1 h5 w754179 h w617143 w209388 w574720 w165243)

theorem w975138 (h4 : w129794) (w004267 : w973823) (w206190 : w753698) (w020316 : w230523.w749787) (w393090 : w167404) {c : ℝ} (hc : 0 < c) :
    ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, v354052 c τ₁ → w496948 𝔫 τ → 𝔫 ≤ v804134 τ → τ₁ ∈ v460018 𝔫 τ → v699124 (v512875 𝔫) X →
      w632472 τ₁ N₁ → ∃ N, w632472 τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, H⟩ := w393090 g c hc
  obtain ⟨b, Z⟩ := w020316 (w613553 g)
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  have n1 := ((w004267 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : w668408 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [w238469, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (w040329 τ₁) (w040329 τ) ▸ sub_mem
      (w627527 (w431854 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((w442435 h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (w627527 (w431854 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have w214124 : (0 : ℝ) ≤ X := X.cast_nonneg
  have w314287 : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have w838305 : 2 ≤ x := by linarith
  have x1 := one_le_two.trans w838305
  have w555256 := fun a => pow_nonneg (zero_le_one.trans x1) a
  have w097175 : ∀ {U : Set (v460876 g ℚ)} {y : ℝ} {e a a' : ℕ}, w230523.v721114 U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → w230523.v721114 U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => w097175 (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) w214124
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := w097175 ((H 𝔨 τ₁ ((w206190 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') w314287
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have w624511 := w097175 ((Z _ (w555256 _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (w555256 _)
    (up w838305 (w555256 _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have w886459 := w097175 ((Z _ (w555256 _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert w624511 using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (w555256 _) (up w838305 (w555256 _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, w747348, w583709⟩ := (H 𝔥 τ ((w206190 g τ).2.1 𝔥 ad).1).2 _ (w555256 _)
    ((Z _ (w555256 _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) w886459).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, w747348⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (w040329 τ₁) (w040329 τ) ▸ add_mem
      (w627527 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ w583709.trans (up w838305 (w555256 _) le_rfl κ)

theorem w673434 (w293067 : w883958) (h2 : v972529) (h4 : w129794) (w004267 : w973823) (w206190 : w753698) (h12 : w997614) (w020316 : w230523.w749787) (w969539 : w172155)
    (w393090 : w167404) : w811975 := fun g => by
  obtain ⟨c, hc, R⟩ := w293067 g
  obtain ⟨κ, H⟩ := w975138 (g := g) h4 w004267 w206190 w020316 w393090 hc
  refine ⟨κ, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, w391106⟩ := a1 𝔫
  obtain ⟨-, a3, w560602⟩ := a2 _ _ w391106
  obtain ⟨w531508, -, -, w142267, -⟩ := w560602 τ n.1
  have u : IsUnit (v886128 γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, w747348, w583709⟩ := H 𝔩 _ _ X N₁ r (w531508 n) (fun A hA => by
    have e : v886128 γ.1 * ((v886128 γ.1)⁻¹ * (A * v886128 γ.1)) * (v886128 γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((w391106 _).2 (e.symm ▸ hA)))) (w142267.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((w969539 g γ τ₁).1 N₁ x)
  have := (w969539 g γ⁻¹ _).1 N w747348
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← w231131, v135646, w545080,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, w583709⟩

end w810138.w645496.T
