import P.M14075
import P.M34773

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.Ab
open w399838.H w399838.H.G
open w399838.K (Sc w219439 o097893)
variable {s : Sc} {D : w063846} {c c₁ c₂ i j : ℕ}
open Matrix w581521.w063846 w581521.H
open w581521.L hiding v834731 w963817
open w581521.v286093 (w680328 w963817 v834731 w627527)
open w581521.w234091 (w568142)
open w581521.w234091.w475849 (w215466 w773200)
open w810138.w527224 (w488775 v968609)
open w810138.w527224.G (w006661 w136660)
theorem w614322 (w395834 : w676155 D c₁) (cg : w838500 D c₂) : ∀ (G : Type) [Group G] (σ σ' : G →* D.w499190 3) (A : Set G) y (B : ℝ) U τ N v,
    2 ≤ B → w488775 B y → w681938 σ A B → w681938 σ' A B → D.w496948 U τ → D.v547096 U N v → (N : ℝ) ≤ B → Stab (w387423 τ τ) (w328107 σ σ' A y) →
      (∀ z ∈ w869456 (w328107 σ σ' A y), Commute z (w678029 v)) ∨
        ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ ((c₁ * (c₁ + 1) + 1) * c₂) ∧ ∀ l, (∀ z ∈ w328107 σ σ' A y, Commute (w293067 l z) (w293067 l v)) → l ∣ m := by
  intro G _ σ σ' A y B U τ N v hB hy s s' hn hp hN st
  obtain ⟨b, n, w, -, hw, li, sp⟩ := w395834 G σ σ' A y B hB hy s s'
  obtain ⟨sub, e⟩ := v072991 hw sp
  have := cg U τ N v n ((fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1) ∘ w) (B ^ (c₁ * (c₁ + 1) + 1)) hn hp (hB.trans (w962675 hB _))
    (hN.trans (w962675 hB _)) (fun i => w006661 (b c₁ _ (hw i)).1 (by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by omega))) li (by unfold Stab; rwa [e])
  rw [e, ← pow_mul] at this
  exact this.imp_right fun ⟨m, h1, h2, h3⟩ => ⟨m, h1, h2, fun l hl => h3 l fun i => hl _ (sub ⟨i, rfl⟩)⟩
theorem w704121 (lv : F.w249175) (eq : w231960) (un : w747509) (w395834 : w676155 D c₁) (cg : w838500 D c₂) : w143082 D ((c₁ * (c₁ + 1) + 1) * c₂) := by
  have rr := w614322 w395834 cg
  generalize (c₁ * (c₁ + 1) + 1) * c₂ = c at rr ⊢
  obtain ⟨e, eq⟩ := eq D
  refine fun G _ ρ 𝒯 A B F gen hB s hs U N v hn hp hN sh => ⟨fun w029510 ⟨b, hb⟩ ne => ?_, fun T hT h1 => ?_⟩
  · have st := w772630 (ρ := ρ) gen
    have w582664 : Stab (w387423 b b) (w860844 ρ A) := w237358 _ _ (w190999
      (by rw [w957317, w775884, mul_one, one_mul, sub_self]; exact zero_mem _) fun j a y hy ih => w658843 lv F (st j) hb hy ih a)
    refine (rr _ _ _ (w917188 ρ A) 1 B U _ N v hB (w006661 w136660 (by linarith)) (by rintro _ ⟨_ | _, a, h, rfl⟩; exacts [sh a h, w029510 a h])
      (by rintro _ ⟨j, a, h, rfl⟩; exact sh a h) hn hp hN fun y hy => w769228 _ _ b b y ▸
        add_mem (F.key false false _ (st false) s hs _ hb y hy) (w582664 y hy)).imp
      (fun h => ⟨s true - s false, fun γ => sub_eq_zero.2 (h _ ?_), fun k => ne (((eq _ hn.1).2 _ ((F.mem s hs).1 _)).1 (by
        rwa [mulVec_sub, w567354, sub_zero] at k)).symm⟩) fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l v' hl => w894543 l (w681738 hl)⟩
    rw [w104569 lv]
    refine w869499 (st false γ) _ ?_
    have := F.key false true _ (st true) s hs _ hb _ (w696644 w585817)
    rwa [w957317, w775884, mul_one, one_mul, ← w550753, sub_sub_sub_cancel_right] at this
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
    refine (rr G _ _ A _ B U _ N v hB hT sh sh hn hp hN w833695).imp (fun h => ⟨s false - v089970 (ρ false T).1 (s false),
      fun γ => sub_eq_zero.2 ?_, fun k => h1 ?_⟩) fun ⟨m, m1, w066881, w894543⟩ => ⟨m, m1, w066881, fun l hl => w894543 l ?_⟩
    · have m : ρ false γ * ρ false T * (ρ false γ)⁻¹ ∈ w244176 (w678029 v) := h _ (w696644 ⟨γ, top γ, rfl⟩)
      have m' : Commute (w678029 ((ρ false γ).1.1 * (ρ false T)⁻¹.1.1 * (ρ false γ)⁻¹.1.1)) (w678029 v) := by
        have := inv_mem m
        rw [conj_inv] at this
        exact this
      have := (h _ (w869499 (st γ) _ (w833695 _ (w696644 w585817)))).mul_left m'
      rw [w064635, w064635, w775884, ← mul_assoc, ← mul_assoc, mul_assoc _ _ (w678029 (ρ false γ).1.1), v825352, mul_one,
        mul_assoc (w678029 (ρ false γ).1.1), sub_mul, mul_assoc (ad D.L ℝ _), m768693, mul_one, ← w104569 lv, ← w550753, ← w104569 lv] at this
      exact this
    · rw [mulVec_sub, w567354, zero_sub, neg_eq_zero] at k
      have e1 := ((eq _ hn.1).2 _ (v286093.w688049 (v905798 lv _) hn.1)).1 k
      have w857491 : ∀ k : ℕ, s false = v089970 ((ρ false T).1 ^ k) (s false) := fun k => by
        induction k with
        | zero => exact (v834731 _).symm
        | succ k ih => rw [pow_succ, w963817, ← e1, ← ih]
      refine Subtype.ext (Units.ext ((un _ _ (max 2 ‖s false‖ ^ e) 0 (F.four false T) fun k => ?_).2 rfl))
      rw [pow_zero, mul_one, ← Units.val_pow_eq_pow_val]
      exact (((((eq _ hn.1).2 _ hn.1).2 1 fun _ => ⟨(one_mul _).ge, (one_mul _).ge⟩).2 _ (le_max_left _ _)
        (one_le_two.trans (le_max_left _ _)) (le_max_right _ _)).2 _ (pow_mem (ρ false T).2 k) (w857491 k)).1
    · rintro _ ⟨γ, -, rfl⟩
      simpa only [w391106] using hl γ
theorem w088327 (lv : F.w249175) (w497427 : F.w973823) (w485162 : F.w814132) (w001567 : w691029 D c) : w514165 D (2 * c) := by
  refine fun G _ ρ 𝒯 _ B F _ hB s hs τ hτ U N v U' N' ha p ⟨x, w838305, w862646⟩ ha' hd hN hn => ?_
  have w464246 : ∀ {U y}, D.w496948 U y → D.w668408 (w568142 D U U) y := fun o => ⟨o.1, w062943, w883247.2 o.2.2⟩
  obtain ⟨W, le, mem, w831843⟩ := v537254 lv F hs (w464246 (w115923 ha.1))
  obtain ⟨V, w456038, w475049, w303567⟩ := (w485162 D W _).1 (w831843 s hs)
  have pf := ((w485162 D V _).2 w475049).2.1
  have w824431 : w398963 W ⊓ D.pp (s false) ≤ w398963 V := (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w627527 w456038)) (by
    rw [w396689 (w831843 s hs), w396689 w475049.1]
    exact Nat.mul_le_mul_left 2 ((w497427 D W _ (w831843 s hs)).2.1 V w475049.1 w303567.ge).1)).ge.trans inf_le_left
  have m1 : V ≤ D.v804134 (s false) := w475049.2 _ (w958473 hn.1).2.1 ((inf_le_inf_right _ (w627527 (w456038.trans le))).trans (v668078 ha.1 ha.2))
  have o' := w115923 ha'.1
  have m0 := (((w497427 D U' _ o').2.1 _ (w115923 (w464246 o')) fun _ m => ⟨m.1, w627527 (fun a q => w215466.2 fun b r => o'.2.1 b r a q) m.2⟩).2
    (Nat.div_le_div_right (Submodule.finrank_mono (le_inf (v668078 ha'.1 o'.2.1) inf_le_right)))).ge
      ⟨hn.1, sub_mem (w464246 hn).2.2 (w464246 o').2.2⟩
  have w066881 : V ≤ U' := m1.trans (sInf_le ⟨o'.2.1, sub_add_cancel (s false) (τ false) ▸ add_mem m0.2 ha'.1.2.2⟩)
  have w894543 : D.v804134 (τ false) ≤ w568142 D W W := sInf_le (w464246 (w831843 τ hτ)).2
  obtain ⟨M, n1, w570428⟩ := w001567 U' V _ N' hn w475049.1 w066881 (fun z q => w601793 pf le_rfl fun a h => w854581 w475049 (w831843 s hs) w456038 w824431
    (w601793 pf w456038 (fun a h => w894543 (ha'.2 z q a (w066881 h))) a h)) pf hd
  refine ⟨V, M, fun h0 => w862646 ?_, w475049, m1, w570428, (Nat.cast_le.2 n1).trans ?_⟩
  · refine (w934931 (U := V) (W := ⊥)).2 (fun w k => ?_) (w824431 ⟨v286093.w807714 (w831843 s hs) (mem x fun γ =>
      w883247.2 ((w136136 p (w115923 ha.1) _).1 (w838305 γ))), _, rfl⟩)
    rw [h0, Submodule.mem_bot] at k
    exact k ▸ funext fun _ => Rat.cast_zero
  · push_cast
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) c
end w581521.w399875.Ab
