import P.M89658
import P.M77512

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712)

variable {A : v166225} {n : ℕ}

private theorem w745576 {L : w140411 A n} (hL : L.v502187) : 101 ≤ L.J := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have hx : (100 : ℝ) ≤ L.x := hU.trans hL.size.2.2.2
  have hH : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have w462571 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have := mul_le_mul w462571 (le_refl (L.H + L.x)) (by linarith) (by linarith)
  linarith [hL.size.1]

private theorem w312673 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.h := by
  have := w745576 hL
  unfold w140411.h
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)

private theorem w828236 {L : w140411 A n} (hL : L.v502187) : L.w630835 = (L.U : ℝ) ^ 2 * L.h := by
  have hU : (0 : ℝ) < L.U := by exact_mod_cast (by have := hL.w883062.1; omega : 0 < L.U)
  unfold w140411.w630835 w140411.h
  field_simp

private theorem w942303 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.w630835 := by
  rw [w828236 hL]
  exact mul_nonneg (by positivity) (w312673 hL)

private theorem w405455 (L : w140411 A n) : 0 ≤ L.ε := by
  unfold w140411.ε
  positivity

private theorem w837146 {L : w140411 A n} (hL : L.v502187) : 0 ≤ L.μ₁ :=
  (by positivity : (0 : ℝ) ≤ (L.U : ℝ) ^ 15 * L.J ^ 2).trans hL.w456622.2.2.1

private theorem w464360 {L : w140411 A n} (hL : L.v502187) : 2 * L.J ≤ L.μ₁ := by
  have w513829 := w745576 hL
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w462571 : (1 : ℝ) ≤ (L.U : ℝ) ^ 15 := one_le_pow₀ (by linarith)
  have h1 : 2 * L.J ≤ L.J ^ 2 := by nlinarith
  have h2 : L.J ^ 2 ≤ (L.U : ℝ) ^ 15 * L.J ^ 2 := le_mul_of_one_le_left (by positivity) w462571
  linarith [hL.w456622.2.2.1]

private theorem w479142 (S : v501792 A n) {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
    {Z : 𝒜 → v936915} {w : σ → 𝒜 → A.v129527} {a : σ × Fin n → ℝ≥0} {y : A.M.F} {e e' p p' m m' : ℝ}
    (h : S.w710721 Z w a y e p m) (he : e ≤ e') (hp : p' ≤ p) (hm : m ≤ m') :
    S.w710721 Z w a y e' p' m' := by
  unfold v501792.w710721 v501792.w953472 v501792.w557519 at *
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB.trans (mul_le_mul_of_nonneg_right hm (zero_le_one.trans A.w943592)),
    fun P hP w982678 => ⟨(hq P hP w982678).1, fun E hE => ((hq P hP w982678).2 E ?_).trans he⟩⟩
  unfold w395727 at *
  exact ⟨hE.1, hE.2.trans hp⟩

private theorem w977628 (hb : w932280) {L : w140411 A n} (hL : L.v502187) {𝒜 : Type}
    [Fintype 𝒜] [DecidableEq 𝒜] {Z : 𝒜 → v936915} {z : 𝒜 → ℝ} (w512847 : w931289 Z z 0)
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) : L.S.w889322 Z L.π := by
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have w462571 : (2 : ℝ) ≤ (L.U : ℝ) ^ 20 := by
    have : (L.U : ℝ) ≤ (L.U : ℝ) ^ 20 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hcard : (Fintype.card 𝒜 : ℝ) ≤ L.N := by exact_mod_cast hN
  have w595136 : (0 : ℝ) ≤ L.N := Nat.cast_nonneg _
  have h2 : 2 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
  have hle : 2 * (Fintype.card 𝒜 : ℝ) * Real.exp (n * L.S.w794754 - L.x) ≤ L.π :=
    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans hL.w987722.2.2.1
  intro P hP
  obtain ⟨E, hE⟩ := (hb Z z L.x w512847).1 L.S hz P hP
  unfold w395727 at *
  exact ⟨E, hE.1, hE.2.trans hle⟩

private theorem w758627 {σ σ' : Type} (o : σ → ℕ) (o' : σ' → ℕ) :
    w272303 (w308158 (n := n) o) (w308158 o') = w308158 (Sum.elim o o') := by
  funext q
  rcases q with ⟨α | α, j⟩ <;> rfl

variable {L : w140411 A n} {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]
  {z : 𝒜 → ℝ} {w : σ → 𝒜 → A.v129527} {o : σ → ℕ} {D : ℝ} {c : ℕ}

private theorem w515348 (hlb : w777329) (hL : L.v502187) (hw : ∀ P, w999350 P w) :
    L.w564828 z w 0 0 0 := by
  classical
  have h0 : w308158 (n := n) (0 : σ → ℕ) = 0 := by
    funext q
    simp [w308158]
  unfold w140411.w564828
  rw [h0]
  simpa using ((hlb L hL).2 z w).1 hw

private theorem w084974 (hlb : w777329) (hL : L.v502187) (h : L.w564828 z w o D c) {D' : ℝ}
    {c' : ℕ} (hD : D ≤ D') (hc : c ≤ c') : L.w564828 z w o D' c' := by
  classical
  unfold w140411.w564828 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ hc
  have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
  have h1 := mul_le_mul_of_nonneg_left hD L.S.w963999
  have h2 := mul_le_mul_of_nonneg_right hc' (w942303 hL)
  have h3 := mul_le_mul_of_nonneg_right hc' (w312673 hL)
  linarith

private theorem w535512 (hlb : w777329) (hL : L.v502187) (h : L.w564828 z w o D c) :
    L.w564828 z w o (D - (L.U : ℝ) ^ 30 * L.x) (c + 1) := by
  classical
  unfold w140411.w564828 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ ?_ (Nat.le_succ c)
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.w883062.1
  have hx : (0 : ℝ) ≤ L.x := by linarith [hL.size.2.2.2]
  have hH : (0 : ℝ) ≤ L.H := by linarith [hL.size.2.2.1]
  have w462571 : (L.U : ℝ) ^ 31 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJx : (L.U : ℝ) ^ 30 * L.x * L.U ≤ L.J := by
    have e : (L.U : ℝ) ^ 30 * L.x * L.U = (L.U : ℝ) ^ 31 * L.x := by ring
    have h1 := mul_le_mul_of_nonneg_right w462571 hx
    have h2 : (L.U : ℝ) ^ 36 * L.x ≤ (L.U : ℝ) ^ 36 * (L.H + L.x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hL.size.1]
  have hκ : L.S.κ ≤ (L.S.lam : ℝ) ^ 2 := by
    have : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 := by positivity
    linarith [hL.lam.2.2]
  have w313145 : (0 : ℝ) < L.U := by linarith
  have key : L.S.κ * ((L.U : ℝ) ^ 30 * L.x) ≤ L.w630835 := by
    unfold w140411.w630835
    rw [le_div_iff₀ w313145]
    have := mul_le_mul hκ hJx (by positivity) (by positivity)
    linarith
  have e : L.S.κ * (D - (L.U : ℝ) ^ 30 * L.x) = L.S.κ * D - L.S.κ * ((L.U : ℝ) ^ 30 * L.x) := by
    ring
  push_cast
  rw [e]
  linarith [w312673 hL]

private theorem w354661 (hlb : w777329) (hL : L.v502187) (h : L.w564828 z w o D c) {τ : Type}
    [Fintype τ] (f : τ → σ) (hf : Function.Injective f)
    (ho : ∀ α, α ∉ Set.range f → o α = 0) : L.w564828 z (w ∘ f) (o ∘ f) D c := by
  classical
  unfold w140411.w564828 at *
  refine (((hlb L hL).2 z w).2 _ _ _ h).2.1 f hf fun q hq => ?_
  simp [w308158, ho q.1 hq]

private theorem w349599 [DecidableEq σ] (w062960 : w669826) (hb : w932280) (w437290 : w567247)
    (hL : L.v502187) (h : L.w564828 z w o D c) (g : Matrix σ σ A.v129527) (ho : ∀ α, o α ≤ n)
    (w557112 : g.det ≠ 0) (w463900 : w370835 g.det ≤ L.J) (hg : ∀ α β, g α β ≠ 0 → o α ≤ o β) (hz : ∀ α, L.x ≤ z α)
    (hN : Fintype.card 𝒜 ≤ L.N) : L.w564828 z (g * Matrix.of w) o D (c + 1) := by
  unfold w140411.w564828 w140411.Lift v501792.w710721 v501792.w557519 at *
  intro Z w512847
  obtain ⟨y, ⟨w971534, w761905, w738747⟩, hr⟩ := h Z w512847
  have w887369 := w977628 hb hL w512847 hz hN
  refine ⟨y, ⟨w971534, w761905, ?_⟩, ?_⟩
  · push_cast
    linarith [w942303 hL, w312673 hL]
  · have hunit := (w062960 L.S).unit g.det L.J w557112 w463900
    refine (w062960 L.S).mono ((w062960 L.S).and hr hunit) ?_ ?_
    · push_cast
      linarith [w464360 hL]
    · intro P hP hq
      obtain ⟨⟨hfr, hrep⟩, hu⟩ := hq
      obtain ⟨E₀, w636585⟩ := w887369 P hP
      refine ⟨(w437290 L.S P w E₀ o g hP hfr w636585.1 ho hu hg).1, fun E hE => ?_⟩
      rw [(w437290 L.S P w E o g hP hfr hE.1 ho hu hg).2]
      refine (hrep E hE).trans ?_
      push_cast
      linarith [w405455 L]

private theorem w782676 (hb : w932280) (hf : v419745) (w392376 : w566316) (hL : L.v502187)
    (h : L.w564828 z w o D c) {𝒜' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] (f : 𝒜' → 𝒜)
    (w' : σ → 𝒜' → A.v129527) (hf' : Function.Injective f) (hw : ∀ α v, v489398 w α v = v489398 w' α (v ∘ f))
    (hz : ∀ α, L.x ≤ z α) (hN : Fintype.card 𝒜 ≤ L.N) (ho : ∀ α, o α ≤ n)
    (hs : ∑ α, o α ≤ L.U) : L.w564828 (z ∘ f) w' o D (c + 1) := by
  classical
  obtain ⟨w007733, -, -, -, -, -, -, w101481, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, w072029⟩ := w439130.E.w730737
  unfold w140411.w564828 w140411.Lift at *
  intro Z' hZ'
  obtain ⟨V, I, -, hV⟩ := w101481 ∅ z
  have hV0 : w931289 V z 0 := ⟨fun b => ⟨I, hV.1 b⟩, le_of_eq (by rw [hV.2, w883264])⟩
  have w072954 : w931289 (V ∘ f) (z ∘ f) 0 := w007733 V z 0 hV0 ⟨f, hf'⟩
  obtain ⟨g, hg⟩ := w072029 (V ∘ f) Z' (z ∘ f) 0 0 w072954 hZ'
  obtain ⟨y, ⟨w971534, -, w738747⟩, hr⟩ := h V hV0
  have hD : A.D y ≤ ((1 : ℝ≥0) : ℝ) *
      (L.S.κ * D + ((c + 1 : ℕ) : ℝ) * L.w630835 + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [w942303 hL, w312673 hL]
  have hrep : L.S.w710721 V w ((1 : ℝ≥0) • w308158 o) y (((1 : ℝ≥0) : ℝ) * (c * L.ε)) (90 * L.π)
      (c * L.μ₁) := by
    rw [one_smul, NNReal.coe_one, one_mul]
    exact w479142 _ hr le_rfl (by linarith [hL.w987722.1]) le_rfl
  have hoff : w932892 (w060389 g (v987712 (fun v : 𝒜 → ℤ => v ∘ f) V)) Z' L.π := by
    unfold w932892 at hg ⊢
    exact hg.trans (by linarith [hL.w987722.1])
  have w169735 : w673423 (fun v : 𝒜 → ℤ => v ∘ f) w' w :=
    ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend f u 0, funext fun α => hf'.extend_apply u 0 α⟩⟩,
      hw⟩
  have hcard : Fintype.card 𝒜' ≤ L.N := (Fintype.card_le_of_injective f hf').trans hN
  have hsum : ∑ q, (w308158 o q : ℝ) ≤ L.U := (w392376 L.S o ho).2.1.trans (by exact_mod_cast hs)
  obtain ⟨y', hy', hr'⟩ := hf L hL V Z' (fun v => v ∘ f) w w' (w308158 o) y g 1 _ _ _ one_pos w971534 hD
    hrep (w977628 hb hL hV0 hz hN) (fun α => hV0.1 α) hoff w169735 hcard hsum
  refine ⟨y', hy', w479142 _ hr' ?_ le_rfl ?_⟩
  · push_cast
    linarith [w405455 L]
  · push_cast
    linarith [w837146 hL]

private theorem w164952 (hlb : w777329) (hls : w700974) (hL : L.v502187) (h : L.w564828 z w o D c)
    {𝒜' σ' : Type} [Fintype 𝒜'] [DecidableEq 𝒜'] [Fintype σ'] {z' : 𝒜' → ℝ}
    {w' : σ' → 𝒜' → A.v129527} {o' : σ' → ℕ} {D' : ℝ} {c' : ℕ} (h' : L.w564828 z' w' o' D' c')
    (w112801 : L.v364617 (Sum.elim z z') (w308158 (Sum.elim o o'))
      (L.S.κ * (D + D') + (c + c' + 1 : ℕ) * L.w630835) (c + c')) :
    L.w564828 (Sum.elim z z') (w286084 w w') (Sum.elim o o') (D + D') (c + c' + 2) := by
  classical
  obtain ⟨w007733, -⟩ := w439130.E.w730737
  have hU : (2 : ℝ) ≤ L.U := by exact_mod_cast (by have := hL.w883062.1; omega : 2 ≤ L.U)
  have h0 := w312673 hL
  have w755921 : ∀ k : ℕ, k ≤ L.U → (k : ℝ) * L.h ≤ L.w630835 / 2 := by
    intro k hk
    have hk' : (k : ℝ) ≤ L.U := by exact_mod_cast hk
    rw [w828236 hL]
    have h1 := mul_le_mul_of_nonneg_right hk' h0
    have h3 : 0 ≤ (L.U : ℝ) * ((L.U : ℝ) - 2) * L.h :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) h0
    have h2 : (L.U : ℝ) * L.h ≤ (L.U : ℝ) ^ 2 * L.h / 2 := by nlinarith
    linarith
  have hc : c ≤ L.U := le_trans (Nat.le_add_right c c') w112801.w361913
  have hc' : c' ≤ L.U := le_trans (Nat.le_add_left c' c) w112801.w361913
  unfold w140411.w564828 at *
  intro Z w512847
  have w718250 : w931289 (Z ∘ Sum.inl) z 0 := w007733 Z (Sum.elim z z') 0 w512847 Function.Embedding.inl
  have w509380 : w931289 (Z ∘ Sum.inr) z' 0 := w007733 Z (Sum.elim z z') 0 w512847 Function.Embedding.inr
  obtain ⟨y₁, ⟨w284153, -, w565229⟩, -⟩ := h _ w718250
  obtain ⟨y₂, ⟨w367303, -, w702232⟩, -⟩ := h' _ w509380
  have n₁ := A.w285291 w284153
  have n₂ := A.w285291 w367303
  have hl₁ : L.Lift z w (w308158 o) (L.S.κ * D + c * L.w630835 + L.w630835 / 2) c :=
    (((hlb L hL).2 z w).2 _ _ _ h).1 _ _ (by linarith [w942303 hL]) le_rfl
  have hl₂ : L.Lift z' w' (w308158 o') (L.S.κ * D' + c' * L.w630835 + L.w630835 / 2) c' :=
    (((hlb L hL).2 z' w').2 _ _ _ h').1 _ _ (by linarith [w942303 hL]) le_rfl
  have e : L.S.κ * D + c * L.w630835 + L.w630835 / 2 + (L.S.κ * D' + c' * L.w630835 + L.w630835 / 2) =
      L.S.κ * (D + D') + ((c + c' + 1 : ℕ) : ℝ) * L.w630835 := by
    push_cast
    ring
  have w501082 := w112801
  rw [← e, ← w758627 o o'] at w501082
  have hsum := hls L hL z z' w w' _ _ _ _ c c' (by linarith [w755921 c hc])
    (by linarith [w755921 c' hc']) w501082 hl₁ hl₂
  rw [e, w758627 o o'] at hsum
  refine (((hlb L hL).2 _ _).2 _ _ _ hsum).1 _ _ ?_ (by omega) Z w512847
  push_cast
  linarith [w942303 hL]

theorem w632645 : w542945 := by
  intro w062960 _ hb hf hlb hls w392376 w437290 A n L hL 𝒜 σ _ _ _ _ z w o D c
  exact ⟨w515348 hlb hL, fun h => ⟨fun _ _ hD hc => w084974 hlb hL h hD hc,
    w535512 hlb hL h,
    fun g ho w557112 w463900 hg hz hN => w349599 w062960 hb w437290 hL h g ho w557112 w463900 hg hz hN,
    fun f hf' ho => w354661 hlb hL h f hf' ho,
    fun f w' hf' hw hz hN ho hs => w782676 hb hf w392376 hL h f w' hf' hw hz hN ho hs,
    fun _ _ _ _ _ w112801 h' => w164952 hlb hls hL h h' w112801⟩⟩

end w439130.w906888.w682013.v992012
