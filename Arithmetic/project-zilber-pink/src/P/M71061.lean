module
public import P.M92860
public import P.M24775
public import P.M13903
public import P.M89008
public import P.M30483
public import P.M74183
public import P.M01722

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w865716.w667124
open w357961 w357961.w080701 w883580.Field w883580.Field.v690086

namespace w060767

theorem w051669 {σ ι D : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype D]
    [DecidableEq D] {m : ℕ} [NeZero m] {E : w131897 → ι → w778835 D m} (hE : w369767 E) {f : σ → ι}
    (hf : Function.Injective f) : w369767 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → w778835 D m) →+ (σ → w778835 D m) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  have h := hE.comp (w904530 φ hφ)
  exact h

theorem w046141 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 0 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (w290141 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ w290141
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by positivity
  rw [mul_add]
  linarith

theorem w809792 {d N m B Q u τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (w290141 : Q ≤ B) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * (2 * N * m / B + 2 * m / Q + N / u) ≤ τ / 4 := by
  have a1 : d * (2 * N * m / B) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ w290141
  have a3 : d * (2 * m / Q) ≤ (4 * N * d * m / Q) / 2 := by
    rw [show d * (2 * m / Q) = 2 * d * m / Q by ring,
      show (4 * N * d * m / Q) / 2 = 2 * N * d * m / Q by ring]
    apply div_le_div_of_nonneg_right _ hQ.le
    have : 0 ≤ d * m := mul_nonneg hd hm
    nlinarith
  have a2 : d * (N / u) = (8 * N * d / u) / 8 := by ring
  have h0 : 0 ≤ 8 * N * d / u := by have : (0 : ℝ) ≤ N := by linarith
                                    positivity
  rw [mul_add, mul_add]
  linarith

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w282440 : (G.w005243 : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.w212115 := G.w992280
  have hq : (0 : ℝ) ≤ G.w005243 := Nat.cast_nonneg _
  calc (G.w005243 : ℝ) = 1 * 1 * G.w005243 := by ring
    _ ≤ c ^ 4 * G.w212115 * G.w005243 := by gcongr
    _ ≤ G.B₀ := G.w761746

def w435368 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : Fin (G.n + 1) :=
  ⟨v498322 G k γ, by
    rcases γ with a | j
    · have := a.2
      simp only [v498322, Sum.elim_inl]
      omega
    · have := j.2
      simp only [v498322, Sum.elim_inr]
      omega⟩

theorem w032838 {k : ℕ} (hk : k < G.n) : Function.Injective (w435368 G hk) := by
  intro γ γ' h
  have h' : v498322 G k γ = v498322 G k γ' := congrArg Fin.val h
  rcases γ with a | j <;> rcases γ' with a' | j'
  · simp only [v498322, Sum.elim_inl] at h'
    exact congrArg Sum.inl (Fin.ext h')
  · have := a.2
    simp only [v498322, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · have := a'.2
    simp only [v498322, Sum.elim_inl, Sum.elim_inr] at h'
    omega
  · simp only [v498322, Sum.elim_inr] at h'
    exact congrArg Sum.inr (Fin.ext (by omega))

theorem w752963 {k : ℕ} (hk : k < G.n) (γ : Fin k ⊕ Fin (G.n - k)) : ((w435368 G hk γ : Fin (G.n + 1)) : ℕ) ≠ k := by
  rcases γ with a | j
  · have := a.2
    simp only [w435368, v498322, Sum.elim_inl]
    omega
  · simp only [w435368, v498322, Sum.elim_inr]
    omega

end w060767

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w883580.Field.v690086.w178017 L} {G : w865716 (w.v072991 1) w.w809109}
  {c : ℕ} {sc : w816080} {g : w566519} {p₀ : v921748 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ}

theorem w938803 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {k : ℕ} (hk : k < G.n) {P : Nat.Primes}
    (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E (fun γ => w.w623945 1 (w038799 G k γ)) := by
  classical
  have hP' : P ∈ w.w467740 := hF.w654594.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, w636585, hpr⟩ := G.w162468 hk.le ((P : ℕ) ^ sc.n)
  have hU := w060767.w051669 w636585 (w060767.w032838 G hk)
  have w833458 := w418774 (w.w564355 P hP') (w.w834790 P hP' sc.n) (w.v072991 1) hU
  refine ⟨fun p o => w099053 (w.v072991 1) (w690271 (w.w834790 P hP' sc.n)) (E₀ o (w060767.w435368 G hk p.1)) p.2,
    ?_, ?_⟩
  · convert w833458
  · intro α τ'
    refine le_trans (w357961.w080701.v724198.w344807 fun o ho => ⟨w060767.w435368 G hk α, w060767.w752963 G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have w290141 := w060767.w282440 G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.w005243 : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.w059889 P hP
      have h2 := hF.w432583
      have hQ : (0 : ℝ) < G.w005243 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      exact w060767.w046141 (by positivity) (by positivity) (by positivity) hQ hu w290141 h1 h2
    · have hiv : w.w623945 1 (w038799 G k α) o = G.w299127 k (v498322 G k α) o := congrFun (w935623 G hk α) o
      show w099053 (w.v072991 1) (w690271 (w.w834790 P hP' sc.n)) (E₀ o (w060767.w435368 G hk α)) τ' =
        w.w293067 P sc.n (τ' • w.w623945 1 (w038799 G k α) o)
      rw [heq, w634148, w414598, hiv]
      simp only [w178017.w293067, dif_pos hP']
      rfl

theorem w747540 (hF : G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ}
    (hk : k < G.n) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ sc.n),
      w.w356504 P sc.n (sc.τ / 4) E (fun γ => w.w623945 1 (w947571 G c₀ k γ)) := by
  classical
  have hP' : P ∈ w.w467740 := hF.w654594.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E₀, w636585, hpr⟩ := G.w286444 hc hk.le ((P : ℕ) ^ sc.n)
  have hU := w060767.w051669 w636585 (w060767.w032838 G hk)
  have w833458 := w418774 (w.w564355 P hP') (w.w834790 P hP' sc.n) (w.v072991 1) hU
  refine ⟨fun p o => w099053 (w.v072991 1) (w690271 (w.w834790 P hP' sc.n)) (E₀ o (w060767.w435368 G hk p.1)) p.2,
    ?_, ?_⟩
  · convert w833458
  · intro α τ'
    refine le_trans (w357961.w080701.v724198.w344807 fun o ho => ⟨w060767.w435368 G hk α, w060767.w752963 G hk α, fun heq => ho ?_⟩)
      (le_trans hpr ?_)
    · have w290141 := w060767.w282440 G
      have h1 : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.w005243 : ℝ) ≤
          sc.τ / 8 := by
        rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
        exact hF.w059889 P hP
      have h2 := hF.w432583
      have hQ : (0 : ℝ) < G.w005243 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hN : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
      exact w060767.w809792 (by positivity) hN (by positivity) hQ hu w290141 h1 h2
    · have hiv : w.w623945 1 (w947571 G c₀ k α) o = G.w143513 c₀ k (v498322 G k α) o :=
        congrFun (w920887 G hc hk α) o
      show w099053 (w.v072991 1) (w690271 (w.w834790 P hP' sc.n)) (E₀ o (w060767.w435368 G hk α)) τ' =
        w.w293067 P sc.n (τ' • w.w623945 1 (w947571 G c₀ k α) o)
      rw [heq, w634148, w414598, hiv]
      simp only [w178017.w293067, dif_pos hP']
      rfl

end w883580.Field.w865716.w667124
