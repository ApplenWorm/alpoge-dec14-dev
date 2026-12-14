module

public import P.M66888

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : w441728 → w049791 → ℕ → Prop}

structure w794264 (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace w794264
variable {c q C : ℕ} (h : w794264 c q C)
include h

lemma v049081 : 2 * 2 ^ q ≤ C := h.eq ▸ Nat.le_add_right _ _
lemma w157361 : c * (c + 8) ≤ C := h.eq ▸ Nat.le_add_left _ _
lemma w805252 : q ≤ C := by
  have := Nat.lt_two_pow_self (n := q)
  have := h.v049081
  omega
lemma v707039 : c + 8 ≤ C := by
  have := h.reset
  have := h.w805252
  omega
lemma v587036 (I : ℕ) : 0 < C ^ I := Nat.pow_pos (lt_of_lt_of_le (by omega) h.v707039)

lemma w289836 (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by nlinarith [h.v707039]

lemma v708517 (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ h.w157361

lemma v536413 {z : ℕ} [Fact (2 ≤ z)] (Γ : v479324 (Fin z) z) : (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  have hz : z ^ q ≤ z ^ C := w150855 h.w805252
  have hq : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  calc (Γ.up q).S + z ^ C = 2 ^ q * (Γ.S + z ^ q) + 1 * (0 + z ^ C) := by simp [v479324.up, v479324.v115716]
    _ ≤ 2 ^ q * (Γ.S + z ^ C) + 2 ^ q * (Γ.S + z ^ C) := by gcongr; exact Nat.zero_le _
    _ = 2 * 2 ^ q * (Γ.S + z ^ C) := by ring
    _ ≤ C * (Γ.S + z ^ C) := Nat.mul_le_mul_right _ h.v049081

lemma w813017 {z : ℕ} [Fact (2 ≤ z)] (Γ : v479324 (Fin z) z) : Γ.v115716 c ≤ C * (Γ.S + z ^ C) := by
  have hq : c ≤ q := by have := h.reset; omega
  exact (w881320 hq).trans ((Nat.le_add_right _ _).trans (h.v536413 Γ))

end w794264

structure w756399 (𝒜 : w892357) (C e I nR K w370372 s B : ℕ) (x : ℝ) : Prop where
  w864005 : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  w457248 : C ^ I * w370372 < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  w797592 : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace w756399
variable {𝒜 : w892357} {c q C e I nR K w370372 s B : ℕ} {x : ℝ} (hc : w794264 c q C)
  (sd : w756399 𝒜 C e (I + 1) nR K w370372 s B x)
include hc sd

omit sd in
lemma w893031 (z : ℕ) : nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z :=
  calc nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * B * z + C * I * B * z := by
        have := hc.v708517 B
        gcongr nR + ?_ * z + _
    _ = nR + C * (I + 1) * B * z := by ring

omit sd in
lemma w035296 : C ^ I * (c * w370372) ≤ C ^ (I + 1) * w370372 := by
  rw [pow_succ, mul_assoc]
  gcongr
  exact (Nat.le_add_right _ _).trans hc.v707039

lemma w912264 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z := by
  refine le_trans ?_ sd.load
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (hc.w289836 K)

lemma move (s' : ℕ) : w286937 𝒜 c nR K w370372 (s + s') ((c + 8) * B) x where
  load := by
    have := Nat.le_mul_of_pos_left (c * (K + 1) + 2) (hc.v587036 I)
    have := sd.w912264 hc
    omega
  w457248 := ((Nat.le_mul_of_pos_left _ (hc.v587036 I)).trans (w035296 hc)).trans_lt
    (sd.w457248.trans_le (v638756 (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((w893031 hc _).trans sd.index)
  size :=
    calc c * ((c + 8) * B) * 𝒜.Γ.v115716 c ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul (hc.v708517 B) (hc.w813017 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
          gcongr
          exacts [le_trans (by omega) hc.v707039, by omega]
      _ ≤ 𝒜.nb := sd.size
  w797592 := by
    refine le_trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ ?_)) sd.w797592
    exact ((Nat.le_add_right _ _).trans hc.v707039).trans (Nat.le_mul_of_pos_right _ (by positivity))

lemma v791119 : w756399 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1)) (c * w370372) s B (x / 2) where
  w864005 := by simpa only [mul_add_one, add_assoc, add_comm e] using sd.w864005
  load := w912264 (𝒜 := 𝒜) hc sd
  w457248 := (w035296 hc).trans_lt sd.w457248
  nodes := by
    have hx : 0 ≤ x := (Nat.cast_nonneg _).trans sd.w797592
    linarith [sd.nodes]
  index := (w893031 hc _).trans sd.index
  size :=
    calc C ^ (I + 1) * B * ((𝒜.Γ.up q).S + 𝒜.z ^ C) ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
          Nat.mul_le_mul_left _ (hc.v536413 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ 𝒜.nb := sd.size
  w797592 := by
    have w797592 := sd.w797592
    push_cast at w797592 ⊢
    rw [pow_succ] at w797592
    linarith

end w756399

private lemma w048330 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  have hc : (0 : ℝ) ≤ c := c.cast_nonneg
  calc l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ 1 / 8 * ((c + 8) * x) ^ 2 + 1 / 8 * (c + 8) ^ 2 * x ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (c : ℝ)]
    _ = ((c + 8) * (x / 2)) ^ 2 := by ring

lemma w359270.v189190 {c q C e f I : ℕ} {l w : ℝ} (h : w359270 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : w794264 c q C) {𝒜 : w892357} {nR N K w370372 s s' B : ℕ} {x : ℝ} (ok : 𝒜.v364617) (hy : 𝒜.v724991 hyp)
    (sd : w756399 𝒜 C e (I + 1) nR K w370372 s B x) (H : w418758 𝒜 0 D nR N K w370372 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    w418758 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B)) (c * (K + 1)) (c * w370372) (s + s')
      (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.w900288
  have w864005 : 𝒜.k + e ≤ 𝒜.km := le_trans (by rw [mul_add_one]; omega) sd.w864005
  have w319290 : ((c + 8) * x) ^ 2 ≤ ((c + 8) * B : ℕ) ^ 2 := by
    push_cast
    gcongr
    exact sd.nodes
  have w043798 := h 𝒜 nR N K w370372 (s + s') ((c + 8) * B) x _ ok hy w864005 (sd.move hc s') w319290 H
  exact (w043798.up (sd.move hc s').load hc.reset).mono le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (w048330 hl)

lemma w359270.w492865 {c q C e f : ℕ} {l w : ℝ} (h : w359270 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2)
    (hc : w794264 c q C) (I : ℕ) : ∀ (𝒜 : w892357) (nR N K w370372 s B k' : ℕ) (x : ℝ), 𝒜.v364617 → 𝒜.v724991 hyp →
    k' = 𝒜.k + e * I → w756399 𝒜 C e I nR K w370372 s B x → w418758 𝒜 0 D nR N K w370372 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : v479324 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      w418758 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1) (C ^ I * w370372) s
        (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    rintro 𝒜 nR N K w370372 s B _ x _ _ rfl sd H
    have load := sd.load
    rw [pow_zero, one_mul] at load
    exact ⟨𝒜.Γ, by simp, H.mono le_rfl (Nat.le_add_right _ _) (Nat.le_add_right _ _) (by omega) (by simp) (by simp)
      (by simp)⟩
  | succ I ih =>
    intro 𝒜 nR N K w370372 s B k' x ok hy hk sd H
    obtain ⟨Γ, hΓ, H'⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' (x / 2) ok hy
      (by simp only [hk, mul_add_one, add_assoc, add_comm e]) (sd.v791119 hc)
      (h.v189190 hl hw hc ok hy sd (by rwa [add_assoc]))
    refine ⟨Γ, hΓ.trans ?_, H'.mono le_rfl (w756399.w893031 hc _) ?_ le_rfl (w756399.w035296 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (hc.v536413 _)
    · simpa only [mul_one] using w756399.w893031 (nR := N) (I := I) (B := B) hc 1

lemma w359270.w883369 {c e f : ℕ} {l w : ℝ} (h : w359270 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) :
    ∃ C, w565168 hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, w794264 c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K w370372 s B ok hy w864005 load w457248 index size w797592 H => ?_⟩
  have start : (B : ℝ) ^ 2 ≤ ((c + 8) * B) ^ 2 := by
    gcongr
    exact le_mul_of_one_le_left B.cast_nonneg (by linarith [c.cast_nonneg (α := ℝ)])
  obtain ⟨Γ, hΓ, H'⟩ := h.w492865 hl hw hc I 𝒜 nR N K w370372 s B _ B ok hy rfl
    ⟨w864005, load, w457248, le_rfl, index, size, Nat.cast_le.2 w797592⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl start)
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.v707039

end
end w357961.v810778.v900361
