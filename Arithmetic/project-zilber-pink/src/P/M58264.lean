import P.M34149
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ w223361 : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ}

theorem w194980.w775631 (D : w194980 Ω χ J Θ) (x : ι → ℂ) (m : ι → ℤ) :
    L Ω (x + w684624 m) Θ = (ex (-v407895 Ω x (w684624 m) / 2) * χ m) • L Ω x Θ := by
  have := w539369 D.form x (w684624 m) Θ
  rw [D.law, map_smul] at this
  rw [mul_smul, this, smul_smul, ← w958366, neg_div, neg_add_cancel, w287139, one_smul]
theorem w194980.w315428 (D : w194980 Ω χ J Θ) {N : ℕ} {x v : ι → ℂ} (hx : (N : ℂ) • x ∈ w091238 ι) (w573381 : v ∈ w091238 ι) :
    L Ω (x + (2 * N : ℂ) • v) Θ = L Ω x Θ := by
  obtain ⟨n, hn⟩ := w351397 Ω hx w573381
  obtain ⟨m, hm⟩ := w841239 N w573381
  rw [mul_smul, two_smul, ← hm, ← map_add, D.w775631, D.w871555, map_add, w830697, hm, w163786, ← w201544, hn,
    w001669 (b := 0) (-n) (by push_cast; ring), w287139, one_mul, one_smul]
theorem w194980.w242935 (D : w194980 Ω χ J Θ) {N N' : ℕ} {X Y : Matrix ι ι ℤ} (h : w217210 N' X Y) (hd : 2 * N ^ 2 ∣ N')
    {x : ι → ℂ} (hx : (N : ℂ) • x ∈ w091238 ι) : L Ω (w871141 X *ᵥ x) Θ = L Ω (w871141 Y *ᵥ x) Θ := by
  obtain ⟨v, w573381, e⟩ := h.w507286 hd hx
  rw [e, D.w315428 (w866382 Y hx) w573381]
theorem w963092 {N N' : ℕ} (h : N ∣ N') : 2 * N ^ 2 ∣ 2 * N' ^ 2 := Nat.mul_dvd_mul_left 2 (pow_dvd_pow_of_dvd h 2)
theorem w666938 {c : ℂ} {x y : ι → ℂ} (hx : c • x ∈ w091238 ι) (hy : c • y ∈ w091238 ι) : c • (x + y) ∈ w091238 ι := by
  rw [smul_add]; exact add_mem hx hy
def Val (σ : ℂ ≃+* ℂ) (Θ w223361 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop :=
  κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y, (N : ℂ) • y ∈ w091238 ι → σ (Θ y) = κ * w223361 (w871141 (u N') *ᵥ y)
def w508730 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ w223361 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (N : ℕ) (y y' : ι → ℂ) (c : ℂ) : Prop :=
  ∀ x, (N : ℂ) • x ∈ w091238 ι → σ (L Ω x Θ y) = c * L Ω (w871141 (u (2 * N ^ 2)) *ᵥ x) w223361 y'
variable {N : ℕ} {y y' : ι → ℂ} {c κ : ℂ}
theorem Val.pm (h : Val σ Θ w223361 u κ) (hN : 0 < N) : w508730 Ω σ Θ w223361 u N 0 0 κ := fun x hx => by
  simpa [v043278, w646786, w287139] using h.2 N _ (by positivity) dvd_rfl x hx
theorem w508730.at (p : w508730 Ω σ Θ w223361 u N y y' c) (h : w568688 Ω σ Θ w223361 u) (D' : w194980 Ω χ' J' w223361) (hN : 0 < N) {M M' : ℕ}
    (hd : M ∣ N) (h0 : 0 < M') (hd' : 2 * M ^ 2 ∣ M') {x : ι → ℂ} (hx : (M : ℂ) • x ∈ w091238 ι) :
    σ (L Ω x Θ y) = c * L Ω (w871141 (u M') *ᵥ x) w223361 y' := by
  rw [p x (w449390 hd hx), ← D'.w242935 (h.w555095 _ _ (by positivity) (w963092 hd)) dvd_rfl hx,
    D'.w242935 (h.w555095 _ _ h0 hd') dvd_rfl hx]
theorem w508730.v375454 (p : w508730 Ω σ Θ w223361 u N y y' c) (h : w568688 Ω σ Θ w223361 u) (D' : w194980 Ω χ' J' w223361) (hN : 0 < N) {M : ℕ}
    (hd : M ∣ N) : w508730 Ω σ Θ w223361 u M y y' c := fun _ hx =>
  p.at h D' hN hd (by have := Nat.pos_of_dvd_of_pos hd hN; positivity) dvd_rfl hx
theorem w508730.w169090 (p : w508730 Ω σ Θ w223361 u N y y' c) (h : w568688 Ω σ Θ w223361 u) (F : w042895 Ω) (hN : 0 < N) {t x : ι → ℂ}
    (ht : (N : ℂ) • t ∈ w091238 ι) (hx : (N : ℂ) • x ∈ w091238 ι) : σ (L Ω t (L Ω x Θ) y) =
      c * L Ω (w871141 (u (2 * N ^ 2)) *ᵥ t) (L Ω (w871141 (u (2 * N ^ 2)) *ᵥ x) w223361) y' := by
  have e : ∀ a b, v407895 Ω a b = -v407895 Ω b a := fun a b => eq_neg_of_add_eq_zero_left (F.v473848 a b)
  rw [w539369 F, w539369 F, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, p _ (w666938 ht hx), e t, e (_ *ᵥ t),
    h.w661164 (by positivity) dvd_rfl hx ht, mulVec_add, mul_left_comm]
theorem w508730.v159054 (p : w508730 Ω σ Θ w223361 u N y y' c) (h : w568688 Ω σ Θ w223361 u) (F : w042895 Ω) (hN : 0 < N) {t : ι → ℂ}
    (ht : (N : ℂ) • t ∈ w091238 ι) : w508730 Ω σ Θ w223361 u N (y + t) (y' + w871141 (u (2 * N ^ 2)) *ᵥ t)
      (c * ex (-v407895 Ω (w871141 (u (2 * N ^ 2)) *ᵥ t) y' / 2) / σ (ex (-v407895 Ω t y / 2))) := fun x hx => by
  have := p.w169090 h F hN ht hx
  rw [v043278, v043278 _ (_ *ᵥ t), map_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff ((map_ne_zero σ).2 (w714227 _)), mul_comm, this, mul_assoc]
theorem w508730.shift (p : w508730 Ω σ Θ w223361 u (2 * N) y y' c) (D' : w194980 Ω χ' J' w223361) {v : ι → ℂ} (w573381 : v ∈ w091238 ι) :
    w508730 Ω σ Θ w223361 u (2 * N) y (y' + (2 * N : ℂ) • v) (c * ex (-(N * v407895 Ω v y'))) := fun x hx => by
  obtain ⟨n, hn⟩ := w351397 Ω w573381 (w866382 (u (2 * (2 * N) ^ 2)) hx)
  rw [p x hx]
  generalize w871141 _ *ᵥ x = z at hn
  rw [v043278, v043278, add_right_comm, mul_smul, D'.w663959 (w841239 N w573381), mul_assoc c, ← mul_assoc (ex _) (ex _),
    ← mul_assoc (_ * _) (ex _), ← w958366, ← w958366]
  congr 2
  refine w001669 (-n) ?_
  simp only [w830697, w201544, w163786] at hn ⊢
  push_cast at hn ⊢
  linear_combination -hn + N * D'.form.v473848 z v

def w465077 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ w223361 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : Prop :=
  ∃ f', w932335 f' ∧ ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N : ℕ, N₀ ∣ N → 0 < N → (∀ y y' c, w508730 Ω σ Θ w223361 u N y y' c → w508730 Ω σ f f' u N y y' c) ∧
    ∀ y, (N : ℂ) • y ∈ w091238 ι → ∀ v ∈ w091238 ι, f' (y + (2 * N : ℂ) • v) = f' y
theorem w568688.w793289 (h : w568688 Ω σ Θ w223361 u) (D : w194980 Ω χ' J' w223361) {f : (ι → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f | ∃ x, w276576 x ∧ f = L Ω x Θ}) : w465077 Ω σ Θ w223361 u f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x, ⟨d, hd, hx⟩, rfl⟩ := hf
    have hx' := w866382 (u (2 * d ^ 2)) hx
    refine ⟨_, (w993605 D.form D.w499379 (w871141 (u (2 * d ^ 2)) *ᵥ x)).1, d, hd, fun N h1 hN =>
      ⟨fun y y' c p t ht => ?_, fun y hy v w573381 => ?_⟩⟩
    · rw [p.w169090 h D.form hN ht (w449390 h1 hx), D.w242935 (h.w555095 _ _ (by positivity) (w963092 h1)) dvd_rfl hx]
    · obtain ⟨n, hn⟩ := w351397 Ω (w449390 h1 hx') w573381
      rw [v043278, v043278, add_right_comm, D.w443008 (w666938 hy (w449390 h1 hx')) w573381]
      congr 1
      refine (w001669 n ?_).symm
      simp only [w830697, w201544, w163786] at hn ⊢
      linear_combination hn
  | zero => exact ⟨0, w090922 0, 1, one_pos, fun N _ _ => ⟨fun _ _ _ _ _ _ => by simp, by simp⟩⟩
  | add f g _ _ h h' =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    obtain ⟨g', hg', N₁, h1, h'⟩ := h'
    refine ⟨f' + g', hf'.add hg', N₀ * N₁, by positivity, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N ((Dvd.intro _ rfl).trans a) b
    obtain ⟨p', q'⟩ := h' N ((Dvd.intro_left _ rfl).trans a) b
    exact ⟨fun y y' c r x hx => by simp only [Pi.add_apply, map_add, p y y' c r x hx, p' y y' c r x hx, mul_add],
      fun y hy v w573381 => by simp only [Pi.add_apply, q y hy v w573381, q' y hy v w573381]⟩
  | smul a f _ h =>
    obtain ⟨f', hf', N₀, h0, h⟩ := h
    refine ⟨σ a • f', (w090922 _).mul hf', N₀, h0, fun N a b => ?_⟩
    obtain ⟨p, q⟩ := h N a b
    exact ⟨fun y y' c r x hx => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, p y y' c r x hx, mul_left_comm],
      fun y hy v w573381 => by simp only [Pi.smul_apply, q y hy v w573381]⟩

theorem w435907 {χ₁ χ₂ w426847 w586010 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' w426446 : Matrix ι ι ℝ} {w700772 w938284 w036907 w059693 : (ι → ℂ) → ℂ}
    {u₁ w188269 : ℕ → Matrix ι ι ℤ} (D₁ : w194980 Ω χ₁ J₁ w700772) (D₂ : w194980 Ω χ₂ J₂ w938284) (D₁' : w194980 Ω w426847 J₁' w036907)
    (D₂' : w194980 Ω w586010 w426446 w059693) (h₁ : w568688 Ω σ w700772 w036907 u₁) (h₂ : w568688 Ω σ w938284 w059693 w188269) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ w700772 w036907 u₁ κ₁) (v₂ : Val σ w938284 w059693 w188269 κ₂) {A B : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (w513829 : w093127 A * J₁ = J₂ * w093127 A) (hB : Bᵀ * Ω * B = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → w217210 N (w188269 N * A) (B * u₁ N)) : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) y y' c, 0 < N →
      w508730 Ω σ w700772 w036907 u₁ (N * N₀) y y' c →
      w508730 Ω σ w938284 w059693 w188269 N ((D : ℂ)⁻¹ • w871141 A *ᵥ y) ((D : ℂ)⁻¹ • w871141 B *ᵥ y') (c * κ₂ / κ₁) := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := w049528 hD hA
  have hβ := w049528 hD hB
  simp only [← smul_mulVec]
  set a := (D : ℂ)⁻¹ • w871141 A with w437290
  set β := (D : ℂ)⁻¹ • w871141 B with w675720
  obtain ⟨w674330, w399631⟩ := w011361 hF ha
  have w977891 : -(w871141 Ω * aᵀ * w871141 Ω) = (D : ℂ)⁻¹ • w871141 (-(Ω * Aᵀ * Ω)) := by simp [w437290, w425287]
  rw [w977891] at w674330 w399631
  generalize -(Ω * Aᵀ * Ω) = A' at w674330 w399631
  set a' := (D : ℂ)⁻¹ • w871141 A' with w841201
  have ha' : a'ᵀ * w871141 Ω * a' = w871141 Ω := by
    calc a'ᵀ * w871141 Ω * a' = (a * a')ᵀ * w871141 Ω * (a * a') := by
          conv_lhs => rw [← ha]
          rw [transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [w399631]; simp
  have w112085 : a * v708981 J₁ = v708981 J₂ * a := by
    rw [w437290, smul_mul_assoc, mul_smul_comm, ← w779682, ← map_mul, ← map_mul, w513829]
  have w459035 : a' * v708981 J₂ = v708981 J₁ * a' := by
    rw [← mul_one (a' * _), ← w399631, ← mul_assoc, mul_assoc a', ← w112085, ← mul_assoc, w674330, one_mul]
  have hp := D₂.proj (w870706 ha' w459035 D₁.w499379) (fun h => D₁.ne (funext fun y => by
      simpa [w674330] using congrFun h (a *ᵥ y))) hD (fun m => funext fun y => by
    have : a' *ᵥ w684624 (((2 * D : ℕ) : ℤ) • m) = w684624 (A' *ᵥ m + A' *ᵥ m) := by
      rw [w959317, w841201, mulVec_smul, smul_mulVec, smul_smul, w313727, map_add, ← two_smul ℂ]
      congr 1; push_cast; field_simp
    rw [w284096 ha', this, D₁.law, D₁.w871555, one_smul])
  obtain ⟨G, hG, N₀, hN₀, hrel⟩ := h₁.w793289 D₁' (f := fun y => w938284 (a *ᵥ y)) (by
    have := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ ℂ fun y => a *ᵥ y) hp
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨a' *ᵥ x, by rw [w841201, smul_mulVec]; exact (hx.mul _).v964276 hD, funext fun y => ?_⟩
    rw [LinearMap.funLeft_apply, w284096 ha', mulVec_mulVec, w674330, one_mulVec])
  obtain ⟨w, -, hw⟩ := h₁.v308409 D₁'
  have w264725 : G = (κ₂ / κ₁) • fun y => w059693 (β *ᵥ y) := by
    refine funext (w932335.v867707 hG ((w090922 _).mul (by simpa using D₂'.w499379.1.comp β.mulVecLin 0)) fun t ht => ?_)
    obtain ⟨N, hN, ht⟩ := ht.v964276 hD
    replace ht := w449390 (Dvd.intro N₀ rfl) ht
    have hN' : 0 < N * N₀ := by positivity
    have c : 0 < 2 * (N * N₀) ^ 2 := by positivity
    have ht' : ((N * N₀ : ℕ) : ℂ) • t ∈ w091238 ι := by
      have := w841239 D ht; rwa [smul_comm, smul_inv_smul₀ h0] at this
    obtain ⟨r1, r2⟩ := hrel _ (Dvd.intro_left _ rfl) hN'
    have e1 := r1 _ _ _ (v₁.pm hN') _ (w866382 (w (2 * (N * N₀) ^ 2)) ht')
    obtain ⟨v, w573381, e⟩ := (w545402.2 (by simpa using (hw _ c).2) : w217210 _ (u₁ _ * w _) 1).w507286 dvd_rfl ht'
    obtain ⟨v', hv', e'⟩ := (w545402.2 (by
      rw [map_mul, w545402.1 (link _ c), map_mul, mul_assoc, (hw _ c).2, mul_one]) :
        w217210 (2 * (N * N₀) ^ 2) (w188269 (2 * (N * N₀) ^ 2) * A * w (2 * (N * N₀) ^ 2)) B).w507286 dvd_rfl ht
    have e2 := v₂.2 _ _ c dvd_rfl _ (w866382 A (w866382 (w (2 * (N * N₀) ^ 2)) ht))
    rw [mulVec_mulVec _ (w871141 (w188269 _)), mulVec_mulVec _ (_ * _), ← map_mul, ← map_mul, e', D₂'.w443008 (w866382 _ ht) hv',
      mulVec_smul, mulVec_smul, mulVec_smul, ← smul_mulVec, ← smul_mulVec] at e2
    simp only [v043278, w646786, neg_zero, zero_div, w287139, one_mul, zero_add] at e1
    rw [mulVec_mulVec _ (w871141 (u₁ _)), ← map_mul, e, map_one, one_mulVec, r2 _ ht' v w573381, e2] at e1
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v₁.1, e1, mul_comm]
  refine ⟨D * D * N₀, by positivity, fun N y y' c hN p x hx => ?_⟩
  have hN' : 0 < N * (D * D * N₀) := by positivity
  have hz : ((N * (D * D * N₀) : ℕ) : ℂ) • (D : ℂ)⁻¹ • a' *ᵥ x ∈ w091238 ι := by
    have := w841239 N₀ (w866382 A' hx)
    rw [w841201, smul_mulVec]; simp only [smul_smul] at this ⊢
    convert this using 2; push_cast; field_simp
  have hz' : ((N * (D * D * N₀) : ℕ) : ℂ) • a' *ᵥ x ∈ w091238 ι := by
    have := w841239 D hz; rwa [smul_comm, smul_inv_smul₀ h0] at this
  have e1 := (hrel _ ((Dvd.intro_left _ rfl).mul_left _) hN').1 _ _ _ p _ hz'
  have e2 := D₂'.w242935 (link _ (by positivity)) dvd_rfl hz
  rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_smul (w871141 A), mulVec_smul (w871141 (u₁ _)),
    mulVec_smul (w871141 B), ← smul_mulVec, ← smul_mulVec, mulVec_mulVec x a, w399631, one_mulVec] at e2
  rw [w284096 ha, mulVec_mulVec, w399631, one_mulVec, w264725, map_smul, Pi.smul_apply, w284096 hβ, ← e2,
    ← D₂'.w242935 (h₂.w555095 _ _ (by positivity) (w963092 (Dvd.intro _ rfl))) dvd_rfl hx] at e1
  rw [e1, smul_eq_mul]; ring

theorem w621556 (f f' : (ι → ℂ) → ℂ) (x y : ι ⊕ ι → ℂ) :
    L (fromBlocks Ω 0 0 Ω) x (fun y => f (y ∘ .inl) * f' (y ∘ .inr)) y =
      L Ω (x ∘ .inl) f (y ∘ .inl) * L Ω (x ∘ .inr) f' (y ∘ .inr) := by
  rw [v043278, v043278, v043278, w332125, neg_add, add_div, w958366, mul_mul_mul_comm]; rfl
theorem w571166 (a b c d : Matrix ι ι ℤ) : w871141 (fromBlocks a b c d) = fromBlocks (w871141 a) (w871141 b) (w871141 c) (w871141 d) := by
  ext (i | i) (j | j) <;> rfl
theorem w763294 {p p' q q' : ι → ℂ} : w508730 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => w223361 (y ∘ .inl) * w223361 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c ↔
    ∀ x z, (N : ℂ) • x ∈ w091238 ι → (N : ℂ) • z ∈ w091238 ι → σ (L Ω x Θ p) * σ (L Ω z Θ q) =
      c * (L Ω (w871141 (u (2 * N ^ 2)) *ᵥ x) w223361 p' * L Ω (w871141 (u (2 * N ^ 2)) *ᵥ z) w223361 q') := by
  simp only [w508730, w621556, w571166, map_zero, fromBlocks_mulVec, zero_mulVec, add_zero, zero_add, map_mul,
    Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h x z ⟨m, hm⟩ ⟨n, hn⟩ => h (Sum.elim x z) ⟨Sum.elim m n, ?_⟩, fun h x ⟨m, hm⟩ =>
    h _ _ ⟨m ∘ .inl, funext fun i => congrFun hm (.inl i)⟩ ⟨m ∘ .inr, funext fun i => congrFun hm (.inr i)⟩⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
theorem w508730.v227210 {q q' : ι → ℂ} {d : ℂ} (h : w508730 Ω σ Θ w223361 u N y y' c) (h' : w508730 Ω σ Θ w223361 u N q q' d) :
    w508730 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr)) (fun y => w223361 (y ∘ .inl) * w223361 (y ∘ .inr))
      (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim y q) (Sum.elim y' q') (c * d) :=
  w763294.2 fun x z hx hz => by rw [h x hx, h' z hz]; ring
theorem w568930 {p p' q q' : ι → ℂ} (h : w508730 (fromBlocks Ω 0 0 Ω) σ (fun y => Θ (y ∘ .inl) * Θ (y ∘ .inr))
    (fun y => w223361 (y ∘ .inl) * w223361 (y ∘ .inr)) (fun N => fromBlocks (u N) 0 0 (u N)) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ w091238 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ w091238 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, w508730 Ω σ Θ w223361 u N p p' a ∧ w508730 Ω σ Θ w223361 u N q q' b ∧ a * b = c := by
  obtain ⟨x₀, hx, h1⟩ := h1
  obtain ⟨z₀, hz, h2⟩ := h2
  rw [← map_ne_zero σ] at h1 h2
  replace h := w763294.1 h
  refine ⟨c * L Ω (w871141 (u (2 * N ^ 2)) *ᵥ z₀) w223361 q' / σ (L Ω z₀ Θ q), c * L Ω (w871141 (u (2 * N ^ 2)) *ᵥ x₀) w223361 p' / σ (L Ω x₀ Θ p),
    fun x a => ?_, fun z a => ?_, ?_⟩ <;> field_simp
  · linear_combination h x z₀ a hz
  · linear_combination h x₀ z hx a
  · linear_combination -c * h x₀ z₀ hx hz
theorem w508730.const {c' : ℂ} (h : w508730 Ω σ Θ w223361 u N y y' c) (h' : w508730 Ω σ Θ w223361 u N y y' c')
    (h1 : ∃ x, (N : ℂ) • x ∈ w091238 ι ∧ L Ω x Θ y ≠ 0) : c ≠ 0 ∧ c = c' := by
  obtain ⟨x, hx, h1⟩ := h1
  rw [← map_ne_zero σ, h x hx] at h1
  exact ⟨left_ne_zero_of_mul h1, mul_right_cancel₀ (right_ne_zero_of_mul h1) ((h x hx).symm.trans (h' x hx))⟩

end w810138.w994896
