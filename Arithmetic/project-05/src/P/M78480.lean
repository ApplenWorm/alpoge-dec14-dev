module
public import P.M70309

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v633830
open w351061 NumberField Height MvPolynomial Module

variable {G : ℕ → ℕ}

private lemma w042015 (hG : w767388 G) (b : ℕ) : 3 * b + 3 ≤ G b :=
  calc 3 * b + 3 ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private lemma w496146 (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le
    (fun b ↦ show b ≤ G b by have := w042015 hG b; omega) h b

private lemma w634731 (hG : w767388 G) {x y n b : ℕ} (hx : x ≤ G^[n] b)
    (hy : y ≤ G^[n] b) : x + y ≤ G^[n + 1] b := by
  rw [Function.iterate_succ_apply']
  have := w042015 hG (G^[n] b)
  omega

private def w632735 (G : ℕ → ℕ) (E d : ℕ) : ℕ → ℕ
  | 0 => 1
  | s + 1 => G (E + d + w632735 G E d s)

private lemma w835600 (hG : w767388 G) (E d s : ℕ) : 0 < w632735 G E d s := by
  cases s with
  | zero => exact Nat.one_pos
  | succ s =>
    change 0 < G (E + d + w632735 G E d s)
    have := w042015 hG (E + d + w632735 G E d s)
    omega

private lemma w807753 (hG : w767388 G) (E d : ℕ) : Monotone (w632735 G E d) :=
  monotone_nat_of_le_succ fun s ↦ show w632735 G E d s ≤ G (E + d + w632735 G E d s) by
    have := w042015 hG (E + d + w632735 G E d s)
    omega

private lemma w038737 (hG : w767388 G) {E d B N : ℕ} (hE : E + d + 1 ≤ G^[N] B) (s : ℕ) :
    E + d + w632735 G E d s ≤ G^[N + 2 * s] B := by
  induction s with
  | zero => simpa [w632735] using hE
  | succ s ih =>
    have h₁ : G (E + d + w632735 G E d s) ≤ G^[N + 2 * s + 1] B := by
      rw [Function.iterate_succ_apply']
      exact hG.1 ih
    have h₂ : E + d ≤ G^[N + 2 * s + 1] B :=
      (Nat.le_add_right _ _).trans (ih.trans (w496146 hG (by omega) B))
    rw [show N + 2 * (s + 1) = N + 2 * s + 1 + 1 by ring]
    exact w634731 hG h₂ h₁

private lemma w680038 {G' : ℕ → ℕ} (w513829 : v383889 1 G G') {K g d : ℕ} (hK : K ≤ g) :
    w632735 G (G^[K + 1] g) d (K + 1) ≤ G' (g + d) := by
  have hG := w513829.1
  have h₀ := w042015 hG (g + d)
  have h₁ : G^[K + 1] g ≤ G^[K + 1] (g + d) := hG.1.iterate _ (Nat.le_add_right g d)
  have h₂ : G (g + d) ≤ G^[K + 1] (g + d) := w496146 hG (by omega : 1 ≤ K + 1) _
  have hE : G^[K + 1] g + d + 1 ≤ G^[K + 1 + 1] (g + d) := by
    rw [add_assoc]
    exact w634731 hG h₁ (by omega)
  have h₃ : G (g + d) ≤ G^[99] (g + d) := w496146 hG (by norm_num : 1 ≤ 99) _
  calc w632735 G (G^[K + 1] g) d (K + 1)
      = G (G^[K + 1] g + d + w632735 G (G^[K + 1] g) d K) := rfl
    _ ≤ G (G^[K + 1 + 1 + 2 * K] (g + d)) := hG.1 (w038737 hG hE K)
    _ = G^[K + 1 + 1 + 2 * K + 1] (g + d) := (Function.iterate_succ_apply' G _ _).symm
    _ ≤ G^[G^[99] (g + d)] (g + d) := w496146 hG (by omega) _
    _ ≤ G' (g + d) := w513829.2 _

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private lemma w211533 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F}
    (h : w536890 e t) (he : e ≤ e') : w536890 e' t := by
  obtain ⟨H, h₀, hb, hz⟩ := h
  exact ⟨H, h₀, w586498 hb he, hz⟩

private lemma w197216 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F]
    [NumberField F] {x : ι → F} {v : σ → ι → F} {g a : ℕ} (h : w899219 g x v) (hga : g ≤ a) :
    w899219 a x v := by
  obtain ⟨α, β, hα, hβ, hlt⟩ := h
  refine ⟨α, β, hα, hβ, lt_of_le_of_lt ?_ hlt⟩
  have hsum : 0 ≤ ∑ l, logHeight₁ (x l) := Finset.sum_nonneg fun l _ ↦ zero_le_logHeight₁ (x l)
  gcongr

private def w793281 (σ : Type) [Fintype σ] : v750023 σ where
  γ := Empty
  U := ∅
  H := Empty.elim
  T := Finset.univ
  R := fun _ ↦ 0

private lemma w855580 (σ : Type) [Fintype σ] (g : ℕ) : (w793281 σ).v074912 g :=
  ⟨(Fintype.card_eq_zero_iff.mpr ⟨nofun⟩).trans_le (Nat.zero_le g), nofun,
    fun _ ↦ by simp [w793281, v992012]⟩

private lemma w854026 {σ F : Type} [Fintype σ] [Field F] (t : σ → F) :
    (w793281 σ).w588642 Empty.elim t :=
  ⟨⟨nofun, fun _ _ _ ↦ funext nofun⟩,
    ⟨fun i hi ↦ absurd (Finset.mem_univ i) hi,
      fun _ w573381 _ ↦ funext fun l ↦ w573381 l (Finset.mem_univ l)⟩⟩

theorem w719839 : w214198 := by
  intro G G' w513829 level g σ ν _ _ _ _ ρ hcard hρ F _ _ x v hx w677666 w619423
  have hG := w513829.1
  obtain ⟨K, hK⟩ : ∃ K, Fintype.card σ = K := ⟨_, rfl⟩
  have w287891 : K ≤ g := by
    have : Fintype.card (σ ⊕ ν) = Fintype.card σ + Fintype.card ν := Fintype.card_sum
    omega
  obtain ⟨E, hE⟩ : ∃ E, G^[K + 1] g = E := ⟨_, rfl⟩
  have w936943 : E ≤ G' g := by
    have h₁ := w042015 hG g
    have h₂ : G g ≤ G^[99] g := w496146 hG (by norm_num : 1 ≤ 99) g
    rw [← hE]
    exact (w496146 hG (by omega : K + 1 ≤ G^[99] g) g).trans (w513829.2 g)
  have w463900 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  have hsucc : ∀ s, w632735 G E (finrank ℚ F) (s + 1) =
      G (E + finrank ℚ F + w632735 G E (finrank ℚ F) s) := fun _ ↦ rfl
  have hpos := w835600 hG E (finrank ℚ F)
  have hmono := w807753 hG E (finrank ℚ F)
  have htop : w632735 G E (finrank ℚ F) (K + 1) ≤ G' (g + finrank ℚ F) := by
    rw [← hE]
    exact w680038 w513829 w287891
  generalize w632735 G E (finrank ℚ F) = m at hsucc hpos hmono htop
  have step : ∀ s a (S : v750023 σ) (c : S.γ → F), s ≤ K → g ≤ a → G^[s + 1] a ≤ E → S.v074912 a →
      S.w588642 c (x ∘ .inl) → (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) →
      w536890 (G' g) (x ∘ .inl) ∨ ∃ (S' : v750023 σ) (c' : S'.γ → F), S'.v074912 (G a) ∧
        S'.w588642 c' (x ∘ .inl) ∧ (∀ j, (m s : ℝ) * ht (c' j) ≤ ∑ l, ht (x l)) ∧
        S'.T.card < S.T.card := by
    intro s a S c hs hga w931121 hS hc w639332
    rw [hsucc] at w639332
    have hm : (0 : ℝ) < m s := by exact_mod_cast hpos s
    have w320622 : a ≤ E := (w496146 hG (Nat.zero_le _) a).trans w931121
    have hr : (1 : ℝ) ≤ ((E + finrank ℚ F + m s : ℕ) : ℝ) * (1 / m s) := by
      rw [mul_one_div, one_le_div hm]
      exact_mod_cast Nat.le_add_left _ _
    have hdisc : (G (E + finrank ℚ F + m s) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
        ∑ l, ht (x l) := by
      refine (mul_le_mul_of_nonneg_right ?_ w463900).trans w619423
      rw [← hsucc]
      exact_mod_cast (hmono (by omega : s + 1 ≤ K + 1)).trans htop
    rcases level a σ ν ρ S (by omega) (fun i ↦ w586498 (hρ i) hga) hS F
        (E + finrank ℚ F + m s) (1 / m s) (by omega) hr x v c hx hc (w197216 w677666 hga)
        hdisc w639332 with h | ⟨S', c', hS', hc', w774704, hT⟩
    · exact .inl (w211533 h
        ((w496146 hG (by omega : 1 ≤ s + 1) a).trans (w931121.trans w936943)))
    · refine .inr ⟨S', c', hS', hc', fun j ↦ ?_, hT⟩
      calc (m s : ℝ) * ht (c' j) ≤ m s * (1 / m s * ∑ l, ht (x l)) := by gcongr; exact w774704 j
        _ = ∑ l, ht (x l) := by field_simp
  have key : ∀ s a (S : v750023 σ) (c : S.γ → F), S.T.card ≤ s → s ≤ K → g ≤ a →
      G^[s + 1] a ≤ E → S.v074912 a → S.w588642 c (x ∘ .inl) →
      (∀ j, (m (s + 1) : ℝ) * ht (c j) ≤ ∑ l, ht (x l)) → w536890 (G' g) (x ∘ .inl) := by
    intro s
    induction s with
    | zero =>
      intro a S c hT hs hga w931121 hS hc w639332
      obtain h | ⟨S', c', -, -, -, hT'⟩ := step 0 a S c hs hga w931121 hS hc w639332
      · exact h
      · omega
    | succ s ih =>
      intro a S c hT hs hga w931121 hS hc w639332
      obtain h | ⟨S', c', hS', hc', w774704, hT'⟩ := step (s + 1) a S c hs hga w931121 hS hc w639332
      · exact h
      rw [Function.iterate_succ_apply] at w931121
      have := w042015 hG a
      exact ih (G a) S' c' (by omega) (by omega) (by omega) w931121 hS' hc' w774704
  exact key K g (w793281 σ) Empty.elim (by rw [← hK]; exact Finset.card_le_univ _) le_rfl
    le_rfl hE.le (w855580 σ g) (w854026 _) nofun

end w439130.V.w618655.v633830
