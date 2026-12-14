import P.M97857
import P.M89388

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

structure w569116 (g n : ℕ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : NumberField F]
  [i₃ : Algebra F w687479]
  [i₄ : Field K]
  [i₅ : Algebra w687479 K]
  [i₆ : w030724 w687479 K]
  C : w209440 F K n
  w236986 : w236986 w687479 K = g

attribute [instance] w569116.i₁ w569116.i₂ w569116.i₃ w569116.i₄ w569116.i₅ w569116.i₆

theorem w602053 {v : AbsoluteValue w687479 ℝ} (w573381 : IsNonarchimedean v) {L N : ℕ} (h : L ≤ N)
    (h1 : v (N.factorial : w687479) = 1) : v (L.factorial : w687479) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have le (n : ℕ) : v (n : w687479) ≤ 1 := w573381.apply_natCast_le_one_of_isNonarchimedean (by simp) (by simp)
  rw [hc, Nat.cast_mul, map_mul] at h1
  nlinarith [le L.factorial, le c, v.nonneg (L.factorial : w687479), v.nonneg (c : w687479)]

theorem w629875 : w627190 := by
  intro hp w344057 sp w379032 w807418 w425014 cl g n n₀ n₁ hg h₀ h₁
  suffices h : ∃ N : ℕ, ∀ c : w569116 g n, ∃ (L : ℕ) (X : Frame w687479 c.K) (s : ℕ) (b : Fin s → w687479)
      (e : ∀ w, Fin (dim g w) → c.K), v414455 g n₀ n₁ N L c.C.z X b e ∧ v721114 c.C g n₀ n₁ N X b e N by
    obtain ⟨N, h⟩ := h
    exact ⟨N, N, N.cast_nonneg, fun F K _ _ _ _ _ _ C hC => h ⟨F, K, C, hC⟩⟩
  by_contra hc
  rw [not_exists] at hc
  choose c hc using fun N => not_forall.mp (hc N)
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, hz₀, hz, halg⟩ := sp.w701285 ℕ (hyperfilter ℕ) w687479 (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (Fin (n + 1) × Fin (n + 1)) (fun t i => (c i).C.G.coeff (box t))
    (fun i => (c i).C.w284285) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := w664375 μ h0 h1
      exact ⟨t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := w030724.w026728 F₀
  obtain ⟨σ, hσ⟩ := sp.w683356 ℕ _ k₀ F₀ w687479 _ φ Φ hl
  obtain ⟨N, L, X₀, s, b, e, hex, hf⟩ := w379032 k₀ F₀ z₀ g n₀ n₁ hz₀ (fun X₀ => by
    obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ w687479 _ φ Φ hl X₀
    obtain ⟨i, hi⟩ := (sp.canon ℕ _ k₀ F₀ w687479 _ φ Φ hl X₀ X σ hX hσ).2.2.exists
    exact hi.symm.trans (c i).w236986) hg h₀ h₁
  obtain ⟨X, hX⟩ := sp.frames ℕ _ k₀ F₀ w687479 _ φ Φ hl X₀
  obtain ⟨C₁, hC₁⟩ := cl ℕ _ k₀ φ _ a₀ hl.const halg _ F₀ _ Φ X₀ X g n₀ n₁ N L z₀ s b e rfl hl hX hf
  obtain ⟨C₂, hC₂⟩ := w344057.w636613 ℕ _ k₀ φ _ a₀ hl.const halg _ b
  obtain ⟨i, h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := (hz.and <| hC₁.and <| hC₂.and <|
    (w807418 ℕ _ k₀ F₀ w687479 _ φ Φ hl X₀ X σ hX hσ g n₀ n₁ N L z₀ s b e hf).and <|
    ((sp.w064923 ℕ _ k₀ F₀ w687479 _ φ Φ hl X₀ X σ hX hσ s b).2 hex).and <|
    (w399698 C₁).and <| (w399698 C₂).and (w399698 N)).exists
  rw [funext h1.1] at h4
  rw [funext h1.2] at h2 h3
  have hN : N ≤ i := by exact_mod_cast w376869
  have w110434 := h4.mono hN
  obtain ⟨r1, r2⟩ := w425014 n _ _ (c i).C g n₀ n₁ N L _ s _ _ h4 h5
  obtain ⟨t1, t2⟩ := w480952 hp (c i).C (box (n := n))
  have le (C : ℝ) (hC : C ≤ i) : C * (ht (fun t => (c i).C.G.coeff (box (n := n) t)) + 1) ≤ i * ((c i).C.H + 1) :=
    mul_le_mul hC (by linarith) (by linarith) (by positivity)
  obtain ⟨M, m1, w066881, w894543⟩ := h2 (c i).F fun t => (h1.2 t).symm ▸ (c i).C.rat _
  exact hc i ⟨L, _, s, _, _, w110434, h4.branch, w110434.card, h4.ne, r1, r2, h3.trans (le _ h7), M, m1,
    w066881.trans (mul_le_mul_of_nonneg_left (le _ w911673) (by positivity)),
    fun v w573381 h => w894543 v w573381 (w602053 w573381 w110434.w253013.2 h)⟩

end w439130.w893729.v999155
