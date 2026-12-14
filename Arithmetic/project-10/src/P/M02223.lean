module
public import P.M06456

@[expose] public section

noncomputable section
namespace w439130.V.v621234
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.v756704
open w439130.w966260.Core (v827334)

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

theorem w282860 {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K 1 x) (h : x ≤ y) : Q ∈ w271546 p dep K 1 y :=
  w606670.2 fun b hb => (w606670.1 hQ b hb).trans h

theorem w256765 {Q : v129527 K dep} {k : ℕ} (hQ : Q ∈ w271546 p dep K 1 k) (a : ℕ) :
    Q ^ a ∈ w271546 p dep K 1 ((a * k : ℕ) : ℝ) := by
  have h := w539713 hQ a
  push_cast
  exact h

end degree

theorem w327504 {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (κ : v943885 Φ B s) {l E p n : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (w080701.w702044 p)} {Q : v129527 (w080701.w702044 p) fun _ : Fin s => n}
    {R : v129527 (w080701.w702044 p) fun _ : v298554 Φ s => n} (h : κ.w042895 𝓜 l E p n c Q R) (a : ℕ) :
    v943885.w042895 𝓜 { κ with N := a * κ.N } (a * l) (a * E) p n c (Q ^ a) (R ^ a) := by
  intro S _ _ T Θ v u c' hdl hW w573381
  have key := h S T Θ v u hdl hW w573381
  have hg : v943885.w464261 𝓜 { κ with N := a * κ.N } (a * l) (a * E) v u = v943885.w464261 𝓜 κ l E v u ^ a := by
    show v (𝓜.w353116 κ.frame) ^ (a * l) * v κ.top ^ (a * E) * (((u κ.side)⁻¹ ^ (a * κ.N) : (WittVector p S)ˣ) :
        WittVector p S) = (v (𝓜.w353116 κ.frame) ^ l * v κ.top ^ E * (((u κ.side)⁻¹ ^ κ.N : (WittVector p S)ˣ) :
        WittVector p S)) ^ a
    rw [mul_pow, mul_pow, ← Units.val_pow_eq_pow_val, ← pow_mul', ← pow_mul', ← pow_mul']
  have hc : ∀ x : WittVector p S, (x ^ a).coeff 0 = x.coeff 0 ^ a := fun x => map_pow WittVector.constantCoeff x a
  have ht : v943885.w719260 𝓜 { κ with N := a * κ.N } v u = v943885.w719260 𝓜 κ v u := rfl
  rw [map_pow, map_pow, key, hg, ht, hc]
  ring

theorem w662396 : w824582 := by
  intro taylor elim γ Φ B _ s 𝓜 I hM hC n hn
  obtain ⟨D', hD'⟩ := taylor γ Φ B s 𝓜 I hM hC n (2 * (s + 1) * n) hn
  refine ⟨D', fun k a => ?_⟩
  obtain ⟨e₀, he₀⟩ := elim s n (a * k) hn
  refine ⟨max e₀ (a * k + D'), fun p _ hp c hc Q₀ w686030 hk => ?_⟩
  obtain ⟨m, J, A, h, hh, w795580, w640775, w817069⟩ := he₀ p (lt_of_le_of_lt (le_max_left _ _) hp) (w080701.w702044 p)
    (Q₀ ^ a) (pow_ne_zero a w686030) (w256765 hk a)
  refine ⟨m, fun i => D p _ (J i) (Q₀ ^ a), A, h, hh, w795580.trans (le_max_left _ _), w640775, fun i =>
    ⟨w282860 (w817069 i).2 (by exact_mod_cast le_max_left _ _), ?_⟩⟩
  intro κ l E R₀ hR₀ hF
  obtain ⟨R', hR', hF'⟩ := hD' p c hc { κ with N := a * κ.N } (a * l) (a * E) (a * k) (Q₀ ^ a) (R₀ ^ a)
    (w256765 hR₀ a) (w327504 𝓜 κ hF a) (J i) (w817069 i).1
  exact ⟨R', w282860 hR' (by exact_mod_cast le_max_right _ _), hF'⟩

end w439130.V.v621234
