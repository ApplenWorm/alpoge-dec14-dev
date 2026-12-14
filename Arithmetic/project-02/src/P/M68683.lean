import P.M30599

open NumberField Module w439130.V.w618655

namespace w439130.w705092.w494574.w911996
open Cone w541206

private theorem w338914 (w903181 : v746865.w920195) {g n r r' : ℕ} {ε ε' B B' : ℝ}
    (h : w820005 g n r ε B) (hr : r' ≤ r) (hε : ε ≤ ε') (hB : B ≤ B') : w820005 g n r' ε' B' := by
  intro F _ _ hF A χ S hA hχ hS
  obtain ⟨E, _, _, _, μ, ν, h₁, h₂, h₃, h₄⟩ := h F (hF.trans hr) A χ S hA hχ hS
  refine ⟨E, inferInstance, inferInstance, inferInstance, μ, ν, h₁, h₂, h₃, h₄.trans ?_⟩
  have p := (w903181.1 F S S).1
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

private theorem w666759 {Q : System} {s s' : ℕ} (h : Q.v074912 s) (hs : s ≤ s') : Q.v074912 s' :=
  have b : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, v992012 s P → v992012 s' P := fun hP =>
    ⟨hP.1.trans hs, hP.2.trans (Nat.pow_le_pow_right two_pos hs)⟩
  ⟨h.1.trans hs, fun i => ⟨b (h.2 i).1, fun S => ⟨b ((h.2 i).2 S).1, b ((h.2 i).2 S).2⟩⟩⟩

private theorem w331226 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega : b < b + 2) ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w761753 {G : ℕ → ℕ} (hG : w767388 G) {b k : ℕ} (hk : k ≤ b + 2) : (b + 2) ^ k ≤ G b :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 b)

private theorem w877084 {f : ℕ → ℕ} (hf : ∀ b, b < f b) (b k : ℕ) : b + k ≤ f^[k] b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := hf (f^[k] b)
    omega

private theorem w496146 {f : ℕ → ℕ} (hf : ∀ b, b < f b) {k k' : ℕ} (h : k ≤ k') (b : ℕ) :
    f^[k] b ≤ f^[k'] b :=
  Function.monotone_iterate_of_id_le (fun x => (hf x).le) h b

private theorem w778456 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 99 ≤ w126701 G b := by
  have h₁ := w877084 (w331226 hG) b (G^[99] b)
  have h₂ := w877084 (w331226 hG) b 99
  show b + 99 ≤ G^[G^[99] b] b
  omega

private theorem w514554 {G : ℕ → ℕ} (hG : w767388 G) : Monotone (w126701 G) := by
  intro b b' h
  show G^[G^[99] b] b ≤ G^[G^[99] b'] b'
  exact ((hG.1.iterate _) h).trans (w496146 (w331226 hG) ((hG.1.iterate 99) h) b')

private theorem w230112 {G : ℕ → ℕ} (hG : w767388 G) {g s : ℕ} (hg : g ≤ s) :
    G (w126701 G s) + w126701 G s * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ w126701 (w126701 G) s := by
  have inc := w331226 hG
  have hJs := w778456 hG s
  set J := w126701 G s with w513829
  set G₂ := G (G J) with hG₂
  have e₁ : 4 * g + 4 ≤ (J + 2) ^ 2 := by nlinarith
  have e₂ : (4 * g + 4) ^ 2 ≤ G J := (Nat.pow_le_pow_left e₁ 2).trans (by
    rw [← pow_mul]
    exact w761753 hG (by omega))
  have e₃ : (4 * g + 2) ^ 4 ≤ G J := by
    have : (4 * g + 2) ^ 4 ≤ ((J + 2) ^ 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    refine this.trans ?_
    rw [← pow_mul]
    exact w761753 hG (by omega)
  have two : 2 ^ (4 * g + 4) ^ 2 ≤ G₂ := by
    set x := (4 * g + 4) ^ 2
    calc 2 ^ x ≤ (x + 2) ^ x := Nat.pow_le_pow_left (by omega) x
      _ ≤ G x := w761753 hG (by omega)
      _ ≤ G₂ := hG.1 e₂
  have fac : small g ≤ G₂ := by
    set y := (4 * g + 2) ^ 4
    calc small g = y.factorial := rfl
      _ ≤ y ^ y := Nat.factorial_le_pow y
      _ ≤ (y + 2) ^ y := Nat.pow_le_pow_left (by omega) y
      _ ≤ G y := w761753 hG (by omega)
      _ ≤ G₂ := hG.1 e₃
  have w641148 : 3 * J + 1 ≤ G₂ := by
    have : (J + 2) ^ 2 ≤ G J := w761753 hG (by omega)
    have := inc (G J)
    nlinarith
  have one : G J ≤ G₂ := (inc _).le
  have three : G (w126701 G s) + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ G^[3] J := by
    have w164789 : G₂ * G₂ ≤ G G₂ := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_left (by omega) 2).trans (w761753 hG (by omega))
    have : J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ J * (3 * G₂) := Nat.mul_le_mul_left _ (by omega)
    calc G J + J * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) ≤ (3 * J + 1) * G₂ := by nlinarith
      _ ≤ G₂ * G₂ := Nat.mul_le_mul_right _ w641148
      _ ≤ G G₂ := w164789
      _ = G^[3] J := rfl
  have four : G^[3] J ≤ w126701 G J := by
    show G^[3] J ≤ G^[G^[99] J] J
    have := w877084 inc J 99
    exact w496146 inc (by omega) J
  have w803773 : w126701 G J ≤ w126701 (w126701 G) s := by
    show (w126701 G)^[2] s ≤ (w126701 G)^[(w126701 G)^[99] s] s
    have w059894 : ∀ b, b < w126701 G b := fun b => by have := w778456 hG b; omega
    have := w877084 w059894 s 99
    exact w496146 w059894 (by omega) s
  exact three.trans (four.trans w803773)

theorem w268131 : w699054 := by
  intro w436464 w960936 w727006 w382262 w396544 G hG height s g n pos hgn
  have hg : g ≤ s := le_of_add_le_left hgn
  have le : s ≤ w126701 G s := by have := w778456 hG s; omega
  have h := w396544 g n (w126701 G s) (1 / ((w126701 G s : ℕ) + 1)) (G (w126701 G s)) pos fun S hS => by
    obtain ⟨Q, co, cell, hQ, size⟩ := w960936 G (w126701 G) ⟨hG, fun _ => le_rfl⟩ g n S pos hS
    exact ⟨Q, co, cell, hQ, height _ Q (w666759 size (w514554 hG hgn)) (w727006 g n S Q co cell pos hQ)
      (w382262 g n S Q co cell pos hQ)⟩
  refine w338914 w436464.w903181 h le (by gcongr) ?_
  exact_mod_cast w230112 hG hg

end w439130.w705092.w494574.w911996
