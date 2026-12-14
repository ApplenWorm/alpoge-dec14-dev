import P.M19918
import P.M68241

set_option autoImplicit false
noncomputable section
namespace w581521.Z.v921748
open Matrix Complex MvPolynomial Filter Topology Metric w581521.w063846 w581521.H w581521.Z.v080436
open w810138.F (v343061)
open w581521.v783488 (w122178)
open w581521.w964983 (w379299 v376252 w731612)
variable {s : ℕ} {w : w779472 s} {D : w063846} {c : w122178 D} {z : w779472 s → w779472 c.N} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {k i ρ ρ' : ℕ} {g : Fin ρ → w427199 D.n ℂ} {P : Fin ρ' → MvPolynomial (Fin c.N) ℂ} {σ : v327689 s i ≃ Fin ρ ⊕ Fin ρ'}
  {T : Finset κ} {c₁ : κ} {p y : w295602 D.n ℝ} {W : Set (w295602 D.n ℝ)}

lemma v578396 {a t x g E V C C' X X' : ℝ} {τ k e₀ e e' : ℕ} (t0 : 0 ≤ t) (ta : t ≤ a) (x0 : 0 ≤ x) (w379932 : x ≤ E * a ^ τ) (w586492 : 0 ≤ g)
    (g1 : g ≤ 1) (w465394 : 0 ≤ E) (w214124 : 0 ≤ X) (w778853 : 0 ≤ X') (w747348 : V ^ 2 ≤ C * g * X' ^ e)
    (w583709 : E * X' ^ (e * (k * (1 + 2 * τ) + e₀)) ≤ C' * X ^ e') : t * x ^ 2 * V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤
      |C| ^ (k * (1 + 2 * τ) + e₀) * |C'| * X ^ e' * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by
  have a0 := t0.trans ta
  have h1 : V ^ (2 * (k * (1 + 2 * τ) + e₀)) ≤ (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg V) (w747348.trans (by gcongr; exact le_abs_self C)) _
  have h2 : a * g ^ k ≤ 1 + a ^ 2 * g ^ k := by
    nlinarith [pow_le_one₀ (n := k) w586492 g1, mul_nonneg (pow_nonneg w586492 k) (sq_nonneg (a - 1)), mul_nonneg (pow_nonneg w586492 k) a0]
  have h3 := w583709.trans (mul_le_mul_of_nonneg_right (le_abs_self C') (pow_nonneg w214124 e'))
  calc _ ≤ a * (E * a ^ τ) ^ 2 * (|C| * g * X' ^ e) ^ (k * (1 + 2 * τ) + e₀) :=
        mul_le_mul (by gcongr) h1 (by rw [pow_mul]; positivity) (by positivity)
    _ = |C| ^ (k * (1 + 2 * τ) + e₀) * (E * X' ^ (e * (k * (1 + 2 * τ) + e₀))) * (E * (a * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by ring
    _ ≤ |C| ^ (k * (1 + 2 * τ) + e₀) * (|C'| * X ^ e') * (E * (1 + a ^ 2 * g ^ k) ^ (1 + 2 * τ)) * g ^ e₀ := by gcongr
    _ = _ := by ring
variable (θ g P σ T c₁) in
def w857780 (n : ℕ) (z : w779472 s → w779472 c.N) (w : w779472 s) : ℂ :=
  θ (c.pt (z w)) c₁ * (∏ j ∈ T, θ (c.pt (z w)) j) ^ 2 * v778588 (w739279 s) (w581994 c g P σ z) w ^ n
variable (θ 𝒯 k) in
def w284578 (n : ℕ) (y : w295602 D.n ℝ) : ℝ := w987572 D θ 𝒯 y * (1 + ‖θ y‖ ^ 2 * v376252 D y ^ k) ^ n
lemma w696701 (n : ℕ) : 0 ≤ w284578 θ 𝒯 k n y := mul_nonneg w856118.w973630 (by unfold w964983.v376252; positivity)
lemma w558173 (cn : w731612) (b : D.Base 3 θ 𝒯) (w357546 : ∀ i, D.w387038 3 k fun y => θ y i) {γ} (h : γ ∈ D.w499190 3) (m : y ∈ D.X) (n : ℕ) :
    w284578 θ 𝒯 k n (v089970 γ y) = w284578 θ 𝒯 k n y := by
  rw [w284578, w284578, w384949.w004847 b m h, w856118.w367788 w357546 h m, ← (w964983.P.w733844 cn (w856118.v905798 h) m).2.2, norm_smul, norm_pow]
  congr 3; ring
lemma w833121 (n : ℕ) (z z' : w779472 s → w779472 c.N) (w : w779472 s) (e : z =ᶠ[𝓝 w] z') : w857780 θ g P σ T c₁ n z w = w857780 θ g P σ T c₁ n z' w := by
  rw [w857780, w857780, e.self_of_nhds, w072504 fun μ => e.mono fun w' h => ?_]
  unfold w581994
  cases σ μ <;> simp only [Sum.elim_inl, Sum.elim_inr, h]
lemma w717994 (w457948 : v783488.v824674) {f : w295602 D.n ℝ → ℂ} (h : f ∈ D.w414667) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) :
    AnalyticAt ℂ (fun w => f (c.pt (z w))) w := (w457948 D c).elim fun _ q => ((q.2.2.2 f).1 h.1 _ m).comp a
lemma w036606 (w457948 : v783488.v824674) (cn : w731612) (a : AnalyticAt ℂ z w) (m : z w ∈ c.Ω) (μ : v327689 s i) : AnalyticAt ℂ (w581994 c g P σ z μ) w := by
  unfold w581994
  cases σ μ
  exacts [w717994 w457948 (w964983.P.w006277 cn _) a m, AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 a) _]
lemma w923878 (w457948 : v783488.v824674) (cn : w731612) (b : D.Base 3 θ 𝒯) (n : ℕ) (z : w779472 s → w779472 c.N) (w : w779472 s) (a : AnalyticAt ℂ z w)
    (m : z w ∈ c.Ω) : AnalyticAt ℂ (w857780 θ g P σ T c₁ n z) w :=
  ((w717994 w457948 (b.w499379 c₁) a m).mul ((Finset.analyticAt_fun_prod T fun j _ => w717994 w457948 (b.w499379 j) a m).pow 2)).mul
    ((w562743 analyticAt_const (w036606 w457948 cn a m)).pow n)
variable (θ i c₁ W) in
def w976467 (F : (w779472 s → w779472 c.N) → w779472 s → ℂ) (q m e : ℕ) (Ψ : w295602 D.n ℝ → ℝ) : Prop := ∀ z w, AnalyticAt ℂ z w → z w ∈ c.Ω →
  (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → ∃ α i₀, w802580 D q α ∧ (∀ j, ‖v343061 θ i₀ (v481252 D α (c.pt (z w))) j‖ ≤ 1) ∧ ∀ A (x : ℝ),
    AnalyticAt ℂ A w → 1 ≤ x → (∀ j, v579169 A i (fun w' => v343061 θ i₀ (v481252 D α (c.pt (z w'))) j) w x) →
      ∀ j, ‖(of (A w)).det ^ m * F z w * v343061 θ c₁ (c.pt (z w)) j‖ ≤ x ^ e * Ψ (c.pt (z w))
lemma w091031 (w223540 : w229598) (w457948 : v783488.v824674) (cn : w731612) (w628987 : w538051) (w636601 : w718683) (b : D.Base 3 θ 𝒯) (w357546 : ∀ i, D.w387038 3 k fun y => θ y i)
    (hp : p ∈ D.X) (hT : T ∈ 𝒯) {C : ℝ} {e : ℕ} (tb : ∀ y ∈ W, ∃ t, w379299 D t ∧ t * t = 1 ∧ t *ᵥ p = y ∧ ∀ z w A (x : ℝ),
      AnalyticAt ℂ z w → AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ W) → 1 ≤ x →
      (∀ j, v579169 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd p j) w x) → ‖v778588 A (w581994 c g P σ z) w‖ ^ 2 ≤ C * v376252 D y * x ^ e)
    (e₀ : ℕ) : ∃ (n q m e' : ℕ) (C₀ : ℝ), 0 < q ∧ 0 ≤ C₀ ∧
      w976467 θ i c₁ W (w857780 θ g P σ T c₁ n) q m e' fun y => C₀ * w284578 θ 𝒯 k (1 + 2 * T.card) y * v376252 D y ^ e₀ := by
  obtain ⟨m, hm⟩ := w223540 s i
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  obtain ⟨q, e', C', q0, hj⟩ := w636601 D κ θ 𝒯 k b w357546 c _ p1 i (e * (k * (1 + 2 * T.card) + e₀))
  obtain ⟨_, _, w779923, -⟩ := (cn D).2.2.2.2
  refine ⟨2 * (k * (1 + 2 * T.card) + e₀), q, m * (2 * (k * (1 + 2 * T.card) + e₀)), e',
    |C| ^ (k * (1 + 2 * T.card) + e₀) * |C'|, q0, by positivity, fun z w a h v => ?_⟩
  obtain ⟨t, r, tt, ty, tb⟩ := tb _ v.self_of_nhds
  obtain ⟨α, i₀, dq, le, hj⟩ := hj t r
  rw [p2, ty] at le hj
  refine ⟨α, i₀, dq, le, fun A x w435247 x1 w555825 j => ?_⟩
  obtain ⟨x', w870831, w359243, w236842⟩ := hj s A (fun w' => c.cd (t *ᵥ c.pt (z w'))) w x w435247 ((w628987 D c t r _ h).1.comp a)
    (by rw [← ty, mulVec_mulVec, tt, one_mulVec]) x1 fun j => (w555825 j).congr
      ((a.continuousAt.eventually (c.op.1.mem_nhds h)).mono fun w' h' => by
        simp only [(c.bij.2 _ (r.2 _ (w929834 h'))).2.1, mulVec_mulVec, tt, one_mulVec])
  have e1 := hm A (fun _ => 1) _ w w435247 analyticAt_const (w036606 (g := g) (P := P) (σ := σ) w457948 cn a h)
  simp only [one_mul, one_pow, mul_one] at e1
  have n0 := pow_pos (norm_pos_iff.2 (b.model.ne _ (w929834 h))) T.card
  have := v578396 (a := ‖θ (c.pt (z w))‖) (norm_nonneg (θ (c.pt (z w)) c₁ * v343061 θ c₁ (c.pt (z w)) j)) (by
      by_cases c : θ (c.pt (z w)) c₁ = 0
      · simp [c]
      · rw [v343061, mul_div_cancel₀ _ c]; exact norm_le_pi_norm _ j)
    (norm_nonneg (∏ j ∈ T, θ (c.pt (z w)) j)) ((div_le_iff₀ n0).1 ((Finset.single_le_sum (f := fun T =>
      ‖∏ j ∈ T, θ (c.pt (z w)) j‖ / ‖θ (c.pt (z w))‖ ^ T.card) (fun _ _ => by positivity) hT).trans_eq w856118.w578830.symm))
    (w779923 _ (w929834 h)).1.le (w779923 _ (w929834 h)).2.1 w856118.w973630 (zero_le_one.trans x1) (zero_le_one.trans w870831)
    (tb z w A x' a w435247 (c.bij.1 _ h).2.symm v w870831 w359243) w236842
  refine (Eq.trans_le ?_ this).trans_eq (by unfold w284578; change _ * (w987572 D θ 𝒯 _ * _) * _ = _; ring)
  rw [← norm_pow, ← norm_pow, ← norm_mul, ← norm_mul, show v778588 A (w581994 c g P σ z) w = _ from e1, w857780, mul_pow, ← pow_mul]
  congr 1; ring

variable {C : D.v410370} {M a : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ} {c₀ : Fin (C.r M)}
  {β : w779472 s → Fin (C.r M) ⊕ Fin (a + 1) × Fin (C.r 3) × Fin (C.r 3) → ℂ}
lemma w313224 (h : 𝒜 0 = 1) (c₁ : Fin (C.r 3)) (y : w295602 D.n ℝ) :
    (v066965 C M 𝒜 c₀ y ∘ fun j => .inr (0, c₁, j)) = v343061 (C.θ 3) c₁ y :=
  congrArg (v343061 (C.θ 3) c₁) ((congrArg (v481252 D · y) h).trans (w129485 y))
lemma v983668 {c₁ : Fin (C.r 3)} {F : (w779472 s → w779472 c.N) → w779472 s → ℂ} {q m e : ℕ} {Ψ : w295602 D.n ℝ → ℝ} (K : w976467 (C.θ 3) i c₁ W F q m e Ψ)
    (w321399 : ∀ y, 0 ≤ Ψ y) (L : w816164 M 𝒜) (w160042 : 𝒜 0 = 1) (w511153 : ∀ α, w802580 D q α → ∃ i, ∃ δ ∈ D.w499190 3, α = w430843 δ * 𝒜 i)
    (h : w925012 c z 𝒜 c₀ β w) {A} {x : ℝ} (w435247 : AnalyticAt ℂ A w) (x1 : 1 ≤ x) (w555825 : ∀ j, ‖β w j‖ ≤ 1 → v579169 A i (fun w => β w j) w x)
    (j : Fin (C.r 3)) {γ} (hγ : γ ∈ D.w499190 M) :
    ‖(of (A w)).det ^ m * w780666 c W F (w678249 c γ z) w * β w (.inr (0, c₁, j))‖ ≤ x ^ e * Ψ (v089970 γ (c.pt (z w))) := by
  rw [← (w533329 hγ h.self_of_nhds.2.1).2]
  replace h := h.v481252 L hγ
  generalize w678249 c γ z = z at h ⊢
  obtain ⟨a1, a2, -, w560602⟩ := h.self_of_nhds
  unfold w780666
  split_ifs with v
  · obtain ⟨α, i₀, dq, le, w236842⟩ := K z w a1 a2 v
    obtain ⟨l, δ, d, rfl⟩ := w511153 α dq
    have e := fun j => h.mono fun w' k => (congrFun k.2.2.2 (.inr (l, i₀, j))).symm.trans (w728636 (v939934 L l) d (w929834 k.2.1) i₀ j).symm
    rw [← w560602, show v066965 C M 𝒜 c₀ _ _ = _ from congrFun (w313224 w160042 c₁ _) j]
    exact w236842 A x w435247 x1 (fun j => (w555825 _ ((congrArg norm (e j).self_of_nhds).trans_le (le j))).congr (e j)) j
  · rw [mul_zero, zero_mul, norm_zero]
    exact mul_nonneg (by positivity) (w321399 _)
variable (c c₁ θ p) in
def w931005 (I : Fin s → κ) (z : w779472 s → w779472 c.N) : Prop := AnalyticAt ℂ z (v343061 θ c₁ p ∘ I) ∧ z (v343061 θ c₁ p ∘ I) = c.cd p ∧
  w380327 (v343061 θ c₁ p) I (fun w => v343061 θ c₁ (c.pt (z w))) (v343061 θ c₁ p ∘ I)
lemma w850824 (sec : w283504) (w620623 : w496632) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (bas : w328365 (v343061 θ c₁ p) I)
    {z' : w779472 s → w779472 c.N} (h : w931005 c θ c₁ p I z) (h' : w931005 c θ c₁ p I z') : z' =ᶠ[𝓝 (v343061 θ c₁ p ∘ I)] z := by
  obtain ⟨f, w085608, hf⟩ := sec s κ _ I bas
  obtain ⟨β, -, u, -⟩ := hf _ w748587 w085608
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  exact v584265 w620623 three_pos dvd_rfl b h.1 h'.1 (h.2.1 ▸ p1) (by rwa [h.2.1, p2]) (h'.2.1.trans h.2.1.symm)
    ((h'.2.2.v584265 (β' := β) (by simpa only [h'.2.1, p2] using u)).trans (h.2.2.v584265 (by simpa only [h.2.1, p2] using u)).symm)
lemma w423373 (w457948 : v783488.v824674) (b : D.Base 3 θ 𝒯) (hp : p ∈ D.X) (n : θ p c₁ ≠ 0) {I : Fin s → κ} (h : w931005 c θ c₁ p I z) :
    Function.Injective (fderiv ℂ z (v343061 θ c₁ p ∘ I)) := by
  obtain ⟨p1, p2, -⟩ := c.bij.2 p hp
  have a : AnalyticAt ℂ (fun v => v343061 θ c₁ (c.pt v) ∘ I) (z (v343061 θ c₁ p ∘ I)) := by
    rw [h.2.1]
    exact analyticAt_pi_iff.2 fun j => (w717994 w457948 (b.w499379 _) analyticAt_id p1).div (w717994 w457948 (b.w499379 _) analyticAt_id p1)
      (p2.symm ▸ n :)
  have := (a.differentiableAt.hasFDerivAt.comp _ h.1.differentiableAt.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (h.2.2.2.mono fun _ k => k.2))
  exact Function.LeftInverse.injective (g := fderiv ℂ (fun v => v343061 θ c₁ (c.pt v) ∘ I) _) fun v => DFunLike.congr_fun this v
lemma w451891 (w620623 : w496632) (w499190 : w681056) (L : w816164 M 𝒜) (w160042 : 𝒜 0 = 1) (hp : p ∈ D.X) (p0 : C.θ M p c₀ ≠ 0) {c₁ : Fin (C.r 3)}
    {I : Fin s → Fin (C.r 3)} (h : w380327 (v066965 C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) β w) (e : β w = v066965 C M 𝒜 c₀ p) :
    w = v343061 (C.θ 3) c₁ p ∘ I ∧ ∃ z, w925012 c z 𝒜 c₀ β w ∧ w931005 c (C.θ 3) c₁ p I z := by
  obtain rfl : w = v343061 (C.θ 3) c₁ p ∘ I := by rw [← h.2.self_of_nhds.2, e, ← w313224 (c₀ := c₀) w160042]; rfl
  obtain ⟨T, hT, t0⟩ := (v576272 L C).model.w344779 p hp
  obtain ⟨z, l, z0⟩ := lift (c := c) L w620623 w499190 hp p0 hT h (e ▸ Finset.prod_ne_zero_iff.2 fun j hj =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 t0 j hj) p0) hp p0 e.symm
  have := w380327.comp (fun j => Sum.inr (0, c₁, j)) (I' := I) h
  rw [w313224 w160042] at this
  exact ⟨rfl, z, l, l.self_of_nhds.1, z0, this.congr (l.mono fun w' k => by simp only [← k.2.2.2, w313224 w160042])⟩

end w581521.Z.v921748
