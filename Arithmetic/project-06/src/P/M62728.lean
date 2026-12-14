module
public import P.M66912
public import P.M25666
public import P.M73365
public import P.M28911
public import P.M61091
public import P.M88599
public import P.M43539
public import P.M73689
public import P.M90834
public import P.M16964
public import P.M66689
public import P.M26679
public import P.M11253

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma w189640 {K : Type} [Field K] [NumberField K]
    {v : HeightOneSpectrum (𝓞 K)} {x : K} (h : 0 ≤ w698702 v x) : v.valuation K x ≤ 1 := by
  have h' : WithZero.log (v.valuation K x) ≤ 0 := by
    unfold w698702 at h
    linarith
  simpa using WithZero.le_exp_of_log_le h'

lemma w466127 (g U : SL(2, ℤ)) :
    ((g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)).trace = (U.1.trace : ZMod p) := by
  have h : (g * U * g⁻¹).1.trace = U.1.trace := by
    have hg : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, Matrix.trace_mul_cycle, hg,
      Matrix.one_mul]
  rw [← h, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp

lemma w444920 {g U : SL(2, ℤ)}
    (h : ∀ s : ZMod p, (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) ≠ s • 1) : ∀ s : ℤ, U.1 ≠ s • 1 := by
  intro s hs
  apply h s
  have e : (g * U * g⁻¹).1 = s • 1 := by
    have hg : g.1 * (g⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [show (g * U * g⁻¹).1 = g.1 * U.1 * (g⁻¹).1 from rfl, hs, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hg]
  ext i j
  rw [Matrix.map_apply, e]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

lemma w557453
    (w144036 : w341627) (w445303 : w032589) (w638893 : w964972) (w328628 : w786731)
    (w350212 : w039463) (w149453 : w198060) (w725057 : w871048) (w513829 : w207341)
    (w146387 : w670075) (w403273 : w356851)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : w478571 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v) (w626395 : w698702 v (6 * p : F) = 0)
    (hj : v.valuation F (w420111 W) ≤ 1) {σ : L ≃ₐ[F] L} {M : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hσ : w432164 w σ) (hM : w384601 P.e σ M) (hns : ∀ s : ZMod p, M ≠ s • 1) :
    ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ v.valuation F (w420111 W - c) < 1 := by
  by_contra w713276
  push Not at w713276
  have h0 := w713276 0 (Or.inl rfl)
  have h1728 := w713276 1728 (Or.inr rfl)
  simp only [Nat.cast_zero, sub_zero, Nat.cast_ofNat] at h0 h1728
  obtain ⟨s, hs⟩ := w463248 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 w146387 w403273 hΔ hp hζ
    P hwv w626395 hj (not_lt.2 h0) (not_lt.2 h1728) hσ hM
  exact hns s hs

lemma w087941 (w144036 : w341627) (w445303 : w032589)
    (w328628 : w786731) (w350212 : w039463) (w403273 : w356851) (w513829 : w207341)
    (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) [Fact p.Prime] :
    ∃ (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0), w026095 ι w K hK v' ∧
      ∀ c : ℕ, (c = 0 ∨ c = 1728) → w128397 K p c := by
  obtain ⟨S₀, w209012, w535596, w009021⟩ :=
    w084695 w144036 w445303 w328628 w350212 w403273 w513829 p (c := 0) (Or.inl rfl)
  obtain ⟨S₁, hS₁, w574983, w836371⟩ :=
    w084695 w144036 w445303 w328628 w350212 w403273 w513829 p (c := 1728) (Or.inr rfl)
  have w873088 : ∀ s ∈ S₀ ∪ S₁, IsAlgebraic ℚ s := by
    rintro s (hs | hs)
    exacts [w535596 s hs, w574983 s hs]
  obtain ⟨K, hK, v', hSK, w855606⟩ := w763244 ι w (S₀ ∪ S₁) (w209012.union hS₁) w873088
  refine ⟨K, hK, v', w855606, fun c hc γ k a b => ?_⟩
  rcases hc with rfl | rfl
  · exact ⟨hSK (Set.mem_union_left _ (w009021 γ k a b).1), hSK (Set.mem_union_left _ (w009021 γ k a b).2)⟩
  · exact ⟨hSK (Set.mem_union_right _ (w836371 γ k a b).1),
      hSK (Set.mem_union_right _ (w836371 γ k a b).2)⟩

theorem w073369
    (w144036 : w341627) (w445303 : w032589) (w541321 : w673922) (w638893 : w964972)
    (w328628 : w786731) (w350212 : w039463) (w149453 : w198060) (w725057 : w871048)
    (w417243 : w828645) (w513829 : w207341) (w410659 : w210971) (w146387 : w670075)
    (w403273 : w356851) (w376242 : w205310)
    (w627371 : w782678) (w177048 : w944028)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (w214667 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (w142671 : 100 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : w478571 F L W₁ p ι ζ)
    (P₂ : w478571 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (w401770 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : w262961 w v)
    (w626395 : w698702 v (6 * p : F) = 0)
    (h₁ : 0 ≤ w698702 v (w420111 W₁)) (h₂ : 0 ≤ w698702 v (w420111 W₂))
    (w509122 : w475894 v (w420111 W₁) ∨ w475894 v (w420111 W₂))
    (w119278 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), w432164 w σ ∧
      w384601 P₁.e σ M₁ ∧ w384601 P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      v463674 ψ M₁ M₂)
    (hτ : P₁.τ = P₂.τ ∨ ∀ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)),
      w384601 P₁.e σ M₁ → w384601 P₂.e σ M₂ → ψ * M₁ = M₂ * ψ) :
    w093904 p A N ρ (algebraMap F L (w420111 W₁)) (algebraMap F L (w420111 W₂)) w
      (w191320 (F := F) w * w541662 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hcomp⟩ := w119278
  have hv₁ := w189640 h₁
  have hv₂ := w189640 h₂
  have w774950 : ψ.det ≠ 0 := hψ ▸ ht
  have w557112 : IsUnit ψ.det := isUnit_iff_ne_zero.2 w774950
  have w421116 : IsUnit ψ := (Matrix.isUnit_iff_isUnit_det ψ).2 w557112
  have w306726 : ∀ s : ZMod p, M₂ ≠ s • 1 := by
    intro s hs
    rcases hcomp with h | ⟨h, -⟩
    · apply hns s
      refine w421116.mul_left_cancel ?_
      rw [h, hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · exact hns s (h.trans hs)
  have w592256 : M₁.trace = M₂.trace := by
    rcases hcomp with h | ⟨h, -⟩
    · have e : M₂ = ψ * M₁ * ψ⁻¹ := by
        rw [h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ w557112, Matrix.mul_one]
      rw [e, Matrix.trace_mul_cycle, Matrix.nonsing_inv_mul _ w557112, Matrix.one_mul]
    · rw [h]
  have hp : 37 ≤ p := by omega
  obtain ⟨c₁, hc₁, w650774⟩ := w557453 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 w146387 w403273 hΔ₁ hp hζ
    P₁ hwv w626395 hv₁ hσ hM₁ hns
  obtain ⟨c₂, hc₂, w369488⟩ := w557453 w144036 w445303 w638893 w328628 w350212 w149453 w725057 w513829 w146387 w403273 w214667 hp hζ
    P₂ hwv w626395 hv₂ hσ hM₂ w306726
  obtain ⟨K, hK, v', w855606, w014942⟩ :=
    w087941 w144036 w445303 w328628 w350212 w403273 w513829 ι w p
  obtain ⟨g₁, hm₁⟩ := w095096 w144036 w445303 w638893 w328628 w350212 w725057 w513829 w146387 w403273 hΔ₁ hp hζ P₁ hwv w626395
    hc₁ w650774 K hK v' w855606 (w014942 c₁ hc₁)
  obtain ⟨g₂', w508750⟩ := w095096 w144036 w445303 w638893 w328628 w350212 w725057 w513829 w146387 w403273 w214667 hp hζ P₂ hwv w626395
    hc₂ w369488 K hK v' w855606 (w014942 c₂ hc₂)
  obtain ⟨U₁, hU₁, w462514⟩ := w752699 w144036 w445303 w541321 w638893 w328628 w149453 w513829 w146387 w403273
    hΔ₁ hp hζ P₁ hwv w626395 hv₁ hc₁ K hK v' w855606 (w014942 c₁ hc₁) hm₁ hσ hM₁
  obtain ⟨w684857, w770667, w393293⟩ := w752699 w144036 w445303 w541321 w638893 w328628 w149453 w513829 w146387 w403273
    w214667 hp hζ P₂ hwv w626395 hv₂ hc₂ K hK v' w855606 (w014942 c₂ hc₂) w508750 hσ hM₂
  have hc : c₁ = c₂ := by
    have e : ((U₁.1.trace : ℤ) : ZMod p) = ((w684857.1.trace : ℤ) : ZMod p) := by
      rw [← w466127 g₁ U₁, ← w466127 g₂' w684857, ← w462514, ← w393293, w592256]
    have t₁ := w158596 c₁ U₁ hU₁ (w444920 (w462514 ▸ hns))
    have t₂ := w158596 c₂ w684857 w770667 (w444920 (w393293 ▸ w306726))
    rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · rfl
    · rcases t₁.1 rfl with h | h <;> rw [h, t₂.2 (by norm_num)] at e <;> simp at e
    · rcases t₂.1 rfl with h | h <;> rw [h, t₁.2 (by norm_num)] at e <;> simp at e
    · rfl
  subst hc
  obtain ⟨g₂, hm₂, hg⟩ : ∃ g₂ : SL(2, ℤ),
      w565782 ι w p (w944130 c₁) P₂.τ (w130661 c₁) g₂ K v' ∧
        (ψ * M₁ = M₂ * ψ ∨ g₁ = g₂) := by
    rcases hτ with h | h
    · exact ⟨g₁, h ▸ hm₁, Or.inr rfl⟩
    · exact ⟨g₂', w508750, Or.inl (h σ M₁ M₂ hM₁ hM₂)⟩
  obtain ⟨U₂, hU₂, w096925⟩ := w752699 w144036 w445303 w541321 w638893 w328628 w149453 w513829 w146387 w403273
    w214667 hp hζ P₂ hwv w626395 hv₂ hc₁ K hK v' w855606 (w014942 c₁ hc₁) hm₂ hσ hM₂
  obtain ⟨s, hcard, hs⟩ := w791641 w627371 w177048 w142671 c₁ hU₁ hU₂ w774950
    (by rw [← w462514]; exact hns) (by rw [← w462514, ← w096925]; exact hcomp)
    (by rw [← w462514, ← w096925]; exact hg)
  have w169087 := w733235 w144036 w445303 w541321 w638893 w328628 w350212 w149453 w725057 w417243 w513829 w410659 w146387 w403273 w376242
    hΔ₁ w214667 hp hζ P₁ P₂ hR ψ hψ ρ hρ w401770 hwv w626395 hc₁ w650774 w369488 K hK v' w855606 (w014942 c₁ hc₁) hm₁ hm₂
    (hR.order ψ _ _ s hψ hs)
  replace w169087 := (div_le_div_of_nonneg_left (b := 3) (by positivity) (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num)).trans w169087
  push_cast at w169087
  have hb : ∀ j : F, 0 ≤ w698702 v j → min 0 (w698702 w (algebraMap F L j) : ℝ) = 0 := by
    intro j hj
    rw [w835629 hwv]
    have : (0 : ℤ) ≤ w191320 (F := F) w * w698702 v j := mul_nonneg (by positivity) hj
    exact min_eq_left (by exact_mod_cast this)
  unfold w093904 w642484 w541662
  rw [hb _ h₁, hb _ h₂, ← hcard]
  have e : (N : ℝ) * (w191320 (F := F) w * ((s.card : ℝ) / 3)) =
      (N * s.card * w191320 (F := F) w : ℝ) / 3 := by ring
  linarith

end w387988
