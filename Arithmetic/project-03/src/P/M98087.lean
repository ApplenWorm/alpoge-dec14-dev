module
public import P.M32888

@[expose] public section

noncomputable section

open w439130.V.w618655

namespace w439130.w250134.w453766

private lemma w579897 (t e : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ((t : ℝ) * x) ^ e ≤ ((t ^ e + e : ℕ) : ℝ) * x ^ (t ^ e + e) := by
  rw [mul_pow]
  gcongr
  · push_cast
    linarith [show (0 : ℝ) ≤ e from e.cast_nonneg]
  · omega

private lemma w802535 {n x y : ℝ} {k a : ℕ} (hn : n ≤ y) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : 1 ≤ y) (hka : k < a) : n * x ^ k ≤ y ^ a :=
  calc n * x ^ k ≤ y * y ^ k := by gcongr
    _ = y ^ (k + 1) := by ring
    _ ≤ y ^ a := pow_le_pow_right₀ hy hka

private def w666467 (d w380176 c' : ℕ) : ℕ :=
  d + 2 * (w380176 + c' + 1) + (w380176 + c' + 1 + 1) * (d + 1) + 3

private def w079681 (d m w380176 c' : ℕ) : ℕ :=
  (10 + w380176 + c' + m) ^ w666467 d w380176 c' + w666467 d w380176 c'

private lemma w767286 {d m w380176 c' D : ℕ} {κ C' : ℝ} (hD : 1 ≤ D) (w169478 : 1 ≤ κ)
    (hκ : κ ≤ w380176 * (D : ℝ) ^ w380176) (w821773 : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (w079681 d m w380176 c' : ℕ) * (D : ℝ) ^ w079681 d m w380176 c' ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤
        (w079681 d m w380176 c' : ℕ) * (D : ℝ) ^ w079681 d m w380176 c' := by
  set a := w380176 + c' + 1
  set b := (a + 1) * (d + 1)
  set e := d + 2 * a + b + 3 with he
  set t := 10 + w380176 + c' + m
  have hc : w079681 d m w380176 c' = t ^ e + e := rfl
  rw [hc]
  set x : ℝ := (D : ℝ)
  have hx : 1 ≤ x := Nat.one_le_cast.mpr hD
  set y : ℝ := t * x
  have ht : (10 + w380176 + c' + m : ℝ) ≤ y := by
    have : ((10 + w380176 + c' + m : ℕ) : ℝ) * 1 ≤ t * x := by gcongr
    push_cast at this
    linarith
  have w275217 : (w380176 : ℝ) ≤ y := by linarith [(c' : ℕ).cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hc' : (c' : ℝ) ≤ y := by linarith [w380176.cast_nonneg (α := ℝ), m.cast_nonneg (α := ℝ)]
  have hm : (m : ℝ) ≤ y := by linarith [w380176.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have w489840 : 10 ≤ y := by linarith [w380176.cast_nonneg (α := ℝ), c'.cast_nonneg (α := ℝ)]
  have hy : 1 ≤ y := by linarith
  have hxy : x ≤ y := by
    have : 1 * x ≤ t * x := by gcongr; push_cast [t]; linarith
    linarith
  have w928099 : κ ≤ y ^ a := hκ.trans (w802535 w275217 (by linarith) hxy hy (by omega))
  have w099918 : C' ≤ y ^ a := hC.trans (w802535 hc' (by linarith) hxy hy (by omega))
  set Q : ℕ := ⌈8 * κ⌉₊ ^ d
  have w146387 : (1 : ℝ) ≤ Q := by
    have : 0 < ⌈8 * κ⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
    exact_mod_cast Nat.one_le_pow _ _ this
  have w611094 : (Q : ℝ) ≤ y ^ ((a + 1) * d) := by
    have hceil : (⌈8 * κ⌉₊ : ℝ) ≤ y ^ (a + 1) :=
      calc (⌈8 * κ⌉₊ : ℝ) ≤ 9 * κ := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 8 * κ)]
        _ ≤ y * y ^ a := by gcongr; linarith
        _ = y ^ (a + 1) := by ring
    rw [pow_mul]
    push_cast [Q]
    gcongr
  have hW : 2 + 8 * Q * κ ≤ y ^ b :=
    calc 2 + 8 * Q * κ ≤ 10 * Q * κ := by nlinarith
      _ ≤ y * y ^ ((a + 1) * d) * y ^ a := by gcongr
      _ = y ^ b := by ring
  have h2 : (2 : ℝ) ^ d * x ≤ y ^ (d + 1) :=
    calc (2 : ℝ) ^ d * x ≤ y ^ d * y := by gcongr; linarith
      _ = y ^ (d + 1) := by ring
  have hy1 : ∀ k : ℕ, (1 : ℝ) ≤ y ^ k := fun k => one_le_pow₀ hy
  have w819175 : 0 ≤ C' := by linarith
  have w547309 : 0 ≤ 2 + 8 * (Q : ℝ) * κ := by positivity
  have w471838 := w579897 t e hx
  constructor
  · calc (2 : ℝ) ^ d * x * (1 + m * C' * ((2 + 8 * Q * κ) * C'))
        ≤ y ^ (d + 1) * (y ^ (2 * a + b + 1) + y ^ (2 * a + b + 1)) := by
          gcongr
          · exact hy1 _
          · calc (m : ℝ) * C' * ((2 + 8 * Q * κ) * C') ≤ y * y ^ a * (y ^ b * y ^ a) := by gcongr
              _ = y ^ (2 * a + b + 1) := by ring
      _ ≤ y ^ (d + 1) * (y * y ^ (2 * a + b + 1)) := by rw [← two_mul]; gcongr; linarith
      _ = y ^ e := by ring
      _ ≤ _ := w471838
  · calc (2 : ℝ) ^ d * x * (c' * x ^ c') ≤ y ^ (d + 1) * y ^ a := by
          gcongr
          exact w802535 hc' (by linarith) hxy hy (by omega)
      _ = y ^ (d + 1 + a) := by ring
      _ ≤ y ^ e := pow_le_pow_right₀ hy (by omega)
      _ ≤ _ := w471838

private lemma w999913 {G : ℕ → ℕ} (hG : w767388 G) {i b d m w380176 c' : ℕ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (w275217 : w380176 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) : w079681 d m w380176 c' ≤ G^[i + 12] b := by
  have h1 : w380176 + c' ≤ G^[i + 1] b := hG.v707039 w275217 hc'
  have ha : w380176 + c' + 1 ≤ G^[i + 2] b := hG.v749740 h1
  have w350689 : w380176 + c' + 1 + 1 ≤ G^[i + 3] b := hG.v749740 ha
  have w110546 : d + 1 ≤ G^[i + 3] b := hG.up (hG.v749740 hd) (by omega)
  have hb : (w380176 + c' + 1 + 1) * (d + 1) ≤ G^[i + 4] b := hG.v904578 w350689 w110546
  have w536068 : 2 * (w380176 + c' + 1) ≤ G^[i + 3] b := hG.v904578 (hG.v764192 (by norm_num)) ha
  have hda : d + 2 * (w380176 + c' + 1) ≤ G^[i + 4] b := hG.v707039 (hG.up hd (by omega)) w536068
  have w941842 : d + 2 * (w380176 + c' + 1) + (w380176 + c' + 1 + 1) * (d + 1) ≤ G^[i + 5] b := hG.v707039 hda hb
  have he : w666467 d w380176 c' ≤ G^[i + 6] b :=
    hG.v707039 w941842 (hG.v764192 (i := i + 3) (by norm_num))
  have w038255 : 10 + w380176 ≤ G^[i + 3] b := hG.v707039 (hG.v764192 (by norm_num)) (hG.up w275217 (by omega))
  have w342257 : 10 + w380176 + c' ≤ G^[i + 4] b := hG.v707039 w038255 (hG.up hc' (by omega))
  have ht : 10 + w380176 + c' + m ≤ G^[i + 5] b := hG.v707039 w342257 (hG.up hm (by omega))
  have hp : (10 + w380176 + c' + m) ^ w666467 d w380176 c' ≤ G^[i + 7] b := hG.v049081 (hG.up ht (by omega)) he
  exact hG.up (hG.v707039 hp (hG.up he (by omega))) (by omega)

theorem w772079 {G : ℕ → ℕ} (hG : w767388 G) {i b d m w380176 c' D : ℕ} {κ C' : ℝ} (hd : d ≤ G^[i] b)
    (hm : m ≤ G^[i] b) (w275217 : w380176 ≤ G^[i] b) (hc' : c' ≤ G^[i] b) (hD : 1 ≤ D) (hκ₁ : 1 ≤ κ)
    (hκ : κ ≤ w380176 * (D : ℝ) ^ w380176) (hC₁ : 1 ≤ C') (hC : C' ≤ c' * (D : ℝ) ^ c') :
    (2 ^ d * D : ℝ) * (1 + m * C' * ((2 + 8 * (⌈8 * κ⌉₊ ^ d : ℕ) * κ) * C')) ≤
        (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b ∧
      (2 ^ d * D : ℝ) * (c' * (D : ℝ) ^ c') ≤ (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
  obtain ⟨h₁, h₂⟩ := w767286 hD hκ₁ hκ hC₁ hC
  have hc := w999913 hG hd hm w275217 hc'
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD
  have hmono : ((w079681 d m w380176 c' : ℕ) : ℝ) * (D : ℝ) ^ w079681 d m w380176 c' ≤
      (G^[i + 12] b : ℕ) * (D : ℝ) ^ G^[i + 12] b := by
    gcongr
  exact ⟨h₁.trans hmono, h₂.trans hmono⟩

end w439130.w250134.w453766
