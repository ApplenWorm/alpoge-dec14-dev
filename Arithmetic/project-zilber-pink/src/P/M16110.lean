import P.M38436

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w125949
open Matrix w581521.L w581521.w063846 w581521.H w581521.w399875.Ab
open w581521.v286093 (w680328 w627527)
open w581521.w234091 (w568142)
open w581521.w234091.w475849 (w215466 w773200)
open w810138.w527224 (w488775 v968609)
open w810138.w527224.G (w006661 w136660)
open w175273 (w345746)

theorem w119877 (lv : F.w249175) (w395834 : w864606) (cg : w175273.w958191) (D : w063846) : ∃ c : ℕ, ∀ (G H : Type) [Group G] [Group H] (ρ : Bool → G →* D.w499190 3) 𝒯,
    w889322 ρ 𝒯 → ∀ s ∈ 𝒯, ∀ (σ σ' : H →* D.w499190 3) (A : Set H) y (B : ℝ) U N v x, 2 ≤ B → w488775 B y → w681938 σ A B → w681938 σ' A B → D.w496948 U (s false) →
    D.v547096 U N v → Stab (w387423 (s false) (s false)) (w328107 σ σ' A y) → v601406 (ρ false) (ρ false) (w328107 σ σ' A y) → w708367 (w328107 σ σ' A y) x →
    ad D.L ℝ (s false) *ᵥ x ≠ 0 → w230289 𝒯 v (s false) ∨ ∃ (w : _) (m : ℕ), w345746 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ z ∈ w328107 σ σ' A y, Commute (w293067 l z) (w293067 l w)) → l ∣ m := by
  obtain ⟨c₁, w395834⟩ := w395834 D
  obtain ⟨c₂, cg⟩ := cg D
  refine ⟨(c₁ * (c₁ + 1) + 1) * c₂, fun G H _ _ ρ 𝒯 F s hs σ σ' A y B U N v x hB hy sh w029510 hn hp st w136914 w910061 ne => ?_⟩
  obtain ⟨b, n, w, -, hw, -, sp⟩ := w395834 H σ σ' A y B hB hy sh w029510
  obtain ⟨sub, e⟩ := v072991 hw sp
  obtain ⟨V, t, k, o⟩ := cg U _ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp
    (hB.trans (w962675 hB _)) (fun i => w006661 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) (by unfold Stab; rwa [e])
  rw [← pow_mul] at o
  exact o.imp (v054026 lv F hs w136914 st t (fun a p => (k a p).trans (forall_congr' fun z => imp_congr_left
    ⟨fun h u m => w337623 (Set.forall_mem_range.2 h) u (e.ge m), fun h i => h _ (w696644 (sub ⟨i, rfl⟩))⟩)) w910061 ne)
    fun ⟨w, m, h0, h1, h2, h3⟩ => ⟨w, m, h0, h1, h2, fun l q hl => h3 l q fun i => hl _ (sub ⟨i, rfl⟩)⟩

def w377686 : Prop := w630900 fun D c _ _ ρ 𝒯 A B => ∀ s ∈ 𝒯, ∀ U N v, D.w496948 U (s false) → D.v547096 U N v → w681938 (ρ false) A B → ¬ w230289 𝒯 v (s false) →
  (w681938 (ρ true) A B → (∃ b, (fun _ => b) ∈ 𝒯) → s true ≠ s false → ∃ (w : _) (m : ℕ), w345746 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (w293067 l (ρ true γ * (ρ false γ)⁻¹).1.1) (w293067 l w)) → l ∣ m) ∧
  ∀ T, w488775 B (ρ false T).1.1 → ρ false T ≠ 1 → ∃ (w : _) (m : ℕ), w345746 D (s false) v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l : ℕ, l.Prime → (∀ γ, Commute (w293067 l (ρ false (γ * T * γ⁻¹)).1.1) (w293067 l w)) → l ∣ m
theorem w968166 (lv : F.w249175) (eq : w231960) (un : w747509) (w395834 : w864606) (cg : w175273.w958191) : w377686 := fun D => by
  obtain ⟨c, rr⟩ := w119877 lv w395834 cg D
  obtain ⟨e, eq⟩ := eq D
  refine ⟨c, fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp sh w597550 => ⟨fun w029510 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩⟩
  · have st := w772630 (ρ := ρ) gen
    have w582664 : Stab (w387423 b b) (w860844 ρ A) := w237358 _ _ (w190999
      (by rw [w957317, w775884, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => w658843 lv F (st j) hb hy ih a)
    obtain ⟨w, m, m0, m1, w066881, w894543⟩ := (rr G _ ρ 𝒯 F s hs _ _ (w917188 ρ A) 1 B U N v (s true - s false) hB (w006661 w136660 (by linarith))
      (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, w029510 a h]) (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp
      (fun y hy => w769228 _ _ b b y ▸ add_mem (F.key false false _ (st false) s hs _ hb y hy) (w582664 y hy)) (st false)
      (fun z h => sub_eq_zero.2 (h _ (by
        have := F.key false true _ (st true) s hs _ hb _ (w696644 w585817)
        rwa [w957317, w775884, mul_one, one_mul, ← w550753, sub_sub_sub_cancel_right] at this)))
      fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by rwa [mulVec_sub, w567354, sub_zero] at k)).symm).resolve_left w597550
    exact ⟨w, m, m0, m1, w066881, fun l q hl => w894543 l q (w681738 hl)⟩
  · have top : ∀ γ, γ ∈ Submonoid.closure A := fun γ => gen ▸ Submonoid.mem_top γ
    have st : v601406 (ρ false) (ρ false) (w328107 (ρ false) (ρ false) A (ρ false T).1.1) := fun γ => w469956 (top γ)
    have w391106 : ∀ γ, (ρ false γ).1.1 * (ρ false T).1.1 * (ρ false γ)⁻¹.1.1 = (ρ false (γ * T * γ⁻¹)).1.1 := fun γ => by
      rw [map_mul, map_mul, map_inv]; rfl
    have w833695 : Stab (w387423 (s false) (s false)) (w328107 (ρ false) (ρ false) A (ρ false T).1.1) := w237358 _ _ fun z hz => by
      obtain ⟨Z, w617143, w020316⟩ := F.split
      rw [← w769228 _ _ Z Z]
      refine add_mem (w020316 _ st s hs _ (w696644 hz)) ?_
      obtain ⟨γ, -, rfl⟩ := hz
      have := w104569 lv (ρ false (γ * T * γ⁻¹)) Z
      rw [w617143] at this
      simp only [w391106]
      rw [w775884, congrArg (· * w678029 _) this, mul_assoc, v825352, mul_one, sub_self]
      exact zero_mem _
    refine ((rr G G ρ 𝒯 F s hs _ _ A _ B U N v (s false - v089970 (ρ false T).1 (s false)) hB hT sh sh hn hp w833695 st
      (fun z h => sub_eq_zero.2 ?_) fun k => h1 ?_).resolve_left w597550).imp fun w ⟨m, m0, m1, w066881, w894543⟩ =>
        ⟨m, m0, m1, w066881, fun l q hl => w894543 l q ?_⟩
    · have m' : Commute (w678029 (ρ false T)⁻¹.1.1) z := inv_mem (show ρ false T ∈ w244176 z from h _ (w696644 w585817))
      have := (h _ (w833695 _ (w696644 w585817))).mul_left m'
      rw [w775884, sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← w104569 lv, ← w550753] at this
      exact this
    · rw [mulVec_sub, w567354, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (v286093.w688049 (v905798 lv _) hn.1)).1 k
      have w857491 : ∀ k : ℕ, s false = v089970 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (v286093.v834731 _).symm
        | succ k ih => rw [pow_succ, v286093.w963817, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (w857491 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [w391106] using hl γ

theorem w612966 (w497427 : F.w973823) (w485162 : F.w814132) (w001567 : w660895) (D : w063846) : ∃ c : ℕ, ∀ (𝒯 : Set (Bool → w295602 D.n ℝ)) (B : ℝ), 2 ≤ B → ∀ s ∈ 𝒯, ∀ τ ∈ 𝒯,
    ∀ U N v U' (N' : ℕ), w261936 D U (s false) → D.v547096 U N v → w230289 𝒯 v (s false) → w261936 D U' (τ false) → D.v699124 U' N' → (N' : ℝ) ≤ B →
      D.w496948 U' (s false) → v721114 D (s false) (B ^ c) := by
  obtain ⟨c, w001567⟩ := w001567 D
  refine ⟨2 * c, fun 𝒯 B hB s hs τ hτ U N v U' N' ha p ⟨V, W, w475049, ne, w456038, w824431, w831843, z⟩ ha' hd hN hn => ?_⟩
  have w464246 : ∀ {U y}, D.w496948 U y → D.w668408 (w568142 D U U) y := fun o => ⟨o.1, w062943, w883247.2 o.2.2⟩
  have pf := ((w485162 D V _).2 w475049).2.1
  have m1 : V ≤ D.v804134 (s false) := w475049.2 _ (w958473 hn.1).2.1 ((inf_le_inf_right _ fun a m =>
    w883247.2 ((w136136 p (w115923 ha.1) _).1 (z a m))).trans (v668078 ha.1 ha.2))
  have o' := w115923 ha'.1
  have m0 := (((w497427 D U' _ o').2.1 _ (w115923 (w464246 o')) fun _ m => ⟨m.1, w627527 (fun a q => w215466.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (v668078 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (w464246 hn).2.2 (w464246 o').2.2⟩
  have w066881 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have w894543 : D.v804134 (τ false) ≤ w568142 D W W := sInf_le (w464246 (w831843 τ hτ)).2
  obtain ⟨M, n1, w570428⟩ := w001567 U' V _ N' hn w475049.1 w066881 (fun z q => w601793 pf le_rfl fun a h => w854581 w475049 (w831843 s hs) w456038 w824431
    (w601793 pf w456038 (fun a h => w894543 (ha'.2 z q a (w066881 h))) a h)) pf hd
  refine ⟨V, M, ne, w475049, m1, w570428, (Nat.cast_le.2 n1).trans ?_⟩
  push_cast
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) c

end w581521.w399875.w125949
