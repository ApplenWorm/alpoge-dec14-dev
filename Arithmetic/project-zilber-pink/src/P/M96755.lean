module

public import P.M69870
public import P.M03355
public import P.M86335
public import P.M85458

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w357961.w560388 w903466 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w357961.w560388.w911996 D)
  {n : ℕ} {T w139207 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))


private theorem w238978 {n : ℕ} (E₁ E₂ : w131897 → ZMod (p ^ n)) : Cone.w999350 E₁ E₂ OnePoint.infty E₂ E₁ := by
  refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => ?_⟩
  · simp [Matrix.det_fin_two]
  · funext ω; simp [v957874, Fin.sum_univ_two]
  · funext ω; simp [v957874, Fin.sum_univ_two]
  · simp [w339665]

open Classical in
theorem w325768 (hW : w356041) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, w849085 n (b α)) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (w814082 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207)
    {τ : ℝ} (hτ : 0 ≤ τ) (w242877 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ ≤ 1 / 2)
    {M : ℕ} [NeZero M] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod M) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) (hM : (M : ℝ) ≤ Real.exp T)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T)
    (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (hV : V none = w136914 X)
    (w846249 : ∀ a, Loc (V (some (.inl a))) ∧ w704569 (V (some (.inl a))) T₀)
    (hV₁ : ∀ b', Loc (V (some (.inr b'))) ∧ w704569 (V (some (.inr b'))) T₁)
    (E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod (p ^ n)) (hE : w098394 τ E V) :
    let x := w839212 S n b E none (some (.inr j))
    ∀ r, w225675 (v812354 p N (w072395 x) r) ^ 2 + 2 * N.card * (hi * w659544 p n (fun b' : σ₁ => b (some (.inr b'))) +
        w517651 p n (b none) (b (some (.inr j)))) - w400455 w139207 T τ (Fintype.card (Option (σ₀ ⊕ σ₁))) N.card ≤
      w225675 (v812354 p (insert OnePoint.infty N) (Function.update (w072395 x) OnePoint.infty (hi.toNNReal • w851296 W T₁)) r) ^ 2 := by
  intro x r
  obtain ⟨E', Δ, Z, w745764, w512847, hA, h1, h2⟩ := w769942.w925308 S j b N hW hT hn hcard hb w536209 hsupp w814082 hk hlo hlh hhi hτ w242877
    X T₀ T₁ w029736 hM w796717 w882960 V hV w846249 hV₁ E hE
  have hnum := w769942.w718890 (T := T) (w139207 := w139207) (lo := lo) (hi := hi) j b N hW hT hn hb w536209 hsupp hint hk w328243
    hlo hlh hhi
  have hint' : ∀ m, ∀ μ ∈ v383305 p, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ :=
    fun m μ _ => hint m μ
  have hd : ∀ m, ∀ μ ∈ v383305 p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · left
      have : (b none m μ : ℝ) = b (some (.inr j)) m μ := by linarith
      exact_mod_cast this
    · right
      exact (w328243 m μ h0).2
  have hex := w427848 S none (some (.inr j)) b N hW (by simp) hb hint' hd w814082 hk E' w745764 w814082
    (w238978 (E' none) (E' (some (.inr j)))) w512847
    ((Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁)))) (by simp) (by simp)
    (by
      intro α hα
      simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hα
      obtain ⟨b', hb', rfl⟩ := hα
      obtain ⟨Δ', Z', w860464, h2', w977972⟩ := hA b' hb'
      exact ⟨Δ', Z', w860464, w977972, h2'⟩)
    hi.toNNReal r
  have hsum : ∑ α ∈ (Finset.univ.erase j).image (fun b' : σ₁ => (some (.inr b') : Option (σ₀ ⊕ σ₁))),
      Cone.v296260 p n (b α) = ∑ b' ∈ Finset.univ.filter (· ≠ j), Cone.v296260 p n (b (some (.inr b'))) := by
    rw [Finset.sum_image (fun x _ y _ h => by simpa using h)]
    congr 1
    ext b'
    simp
  rw [hsum] at hex
  rw [w769942.w400087] at hex ⊢
  rw [w769942.w400087] at hex ⊢
  have w354103 : 0 ≤ w139207 := by linarith
  have hφ : 0 ≤ w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := Real.sqrt_nonneg _
  have w944431 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT (by norm_num)
  have w347809 : 0 ≤ w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    positivity
  have w618193 : w139207 ^ 2 * T ^ 2 ≤ w139207 ^ 2 * T ^ 4 * (1 + N.card ^ 2 * w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2)) := by
    have : (1 : ℝ) ≤ 1 + N.card ^ 2 * w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by
      have : 0 ≤ (N.card : ℝ) ^ 2 * w176568 (8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * τ) (3 * T ^ 2) := by positivity
      linarith
    calc w139207 ^ 2 * T ^ 2 ≤ w139207 ^ 2 * T ^ 4 := by gcongr
      _ = w139207 ^ 2 * T ^ 4 * 1 := by ring
      _ ≤ _ := by gcongr
  simp only [w400455]
  linarith

end w883580
