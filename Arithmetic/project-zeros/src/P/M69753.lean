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

lemma v049081 : 2 * 2 ^ q ≤ C := by
  rw [h.eq]; exact Nat.le_add_right _ _
lemma w157361 : c * (c + 8) ≤ C := by
  rw [h.eq]; exact Nat.le_add_left _ _
lemma w805252 : q ≤ C := by
  have := h.v049081; have : q < 2 ^ q := Nat.lt_two_pow_self; omega
lemma v707039 : c + 8 ≤ C := by
  have := h.w805252; have := h.reset; omega
lemma v587036 (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by have := h.v707039; omega)

lemma w289836 (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.v707039; nlinarith

lemma v708517 (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right B h.w157361

lemma v536413 {z : ℕ} [Fact (2 ≤ z)] (Γ : v479324 (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (w150855 (z := z) h.w805252) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.v049081
  rw [mul_assoc] at h3; omega

lemma w813017 {z : ℕ} [Fact (2 ≤ z)] (Γ : v479324 (Fin z) z) : Γ.v115716 c ≤ C * (Γ.S + z ^ C) :=
  (w933934.w813017 (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.v536413 Γ))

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
lemma w893031 (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  have := Nat.mul_le_mul_right z (hc.v708517 B)
  have e : C * (I + 1) * B * z = C * I * B * z + C * B * z := by ring
  omega

omit sd in
lemma w035296 : C ^ I * (c * w370372) ≤ C ^ (I + 1) * w370372 := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := hc.v707039; omega))

lemma w912264 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.w289836 K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : w286937 𝒜 c nR K w370372 (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.v587036 I)).trans (w912264 hc sd))
  w457248 := ((Nat.le_mul_of_pos_left _ (hc.v587036 I)).trans (w035296 hc)).trans_lt
    (sd.w457248.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((w893031 hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.v708517 B) (hc.w813017 _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.v707039; gcongr <;> omega
      _ ≤ _ := sd.size
  w797592 := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.v707039.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.w797592

lemma v791119 : w756399 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * w370372) s B (x / 2) where
  w864005 := by have := sd.w864005; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (w912264 hc sd).trans le_rfl
  w457248 := (w035296 hc).trans_lt sd.w457248
  nodes := by have := (Nat.cast_nonneg _).trans sd.w797592; linarith [sd.nodes]
  index := (w893031 hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.v536413 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  w797592 := by
    have := sd.w797592; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end w756399

private lemma w048330 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma w359270.v189190 {c q C e f I : ℕ} {l w : ℝ} (h : w359270 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : w794264 c q C) {𝒜 : w892357} {nR N K w370372 s s' B : ℕ} {x : ℝ}
    (ok : 𝒜.v364617) (hy : 𝒜.v724991 hyp) (sd : w756399 𝒜 C e (I + 1) nR K w370372 s B x)
    (H : w418758 𝒜 0 D nR N K w370372 (s + s' + f) x (((c + 8) * x) ^ 2)) :
    w418758 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B))
      (c * (K + 1)) (c * w370372) (s + s') (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.w900288
  have mv := w756399.move hc sd s'
  refine ((h 𝒜 nR N K w370372 (s + s') ((c + 8) * B) x _ ok hy ?_ mv ?_ H).up mv.load hc.reset).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (w048330 hl)
  · exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.w864005
  · have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
    have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
    push_cast; nlinarith

lemma w359270.w492865 {c q C e f : ℕ} {l w : ℝ} (h : w359270 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : w794264 c q C) (I : ℕ) :
    ∀ (𝒜 : w892357) (nR N K w370372 s B k' : ℕ) (x : ℝ), 𝒜.v364617 → 𝒜.v724991 hyp →
    k' = 𝒜.k + e * I → w756399 𝒜 C e I nR K w370372 s B x →
    w418758 𝒜 0 D nR N K w370372 (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : v479324 (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      w418758 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * w370372) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K w370372 s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by rw [pow_zero, one_mul]; exact Nat.le_add_right _ _, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K w370372 s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.v791119 hc)
      (w359270.v189190 h hl hw hc ok hy sd H)
    have hN := w756399.w893031 (nR := N) (B := B) (I := I) hc 1
    simp only [mul_one] at hN
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.v536413 _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (w756399.w893031 hc _) hN le_rfl (w756399.w035296 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

lemma w359270.w883369 {c e f : ℕ} {l w : ℝ} (h : w359270 hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, w565168 hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, w794264 c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K w370372 s B ok hy hk hK hY hR hS hH H => ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Γ, hΓ, H'⟩ := w359270.w492865 h hl hw hc I 𝒜 nR N K w370372 s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left hB (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.v707039

end
end w357961.v810778.v900361
