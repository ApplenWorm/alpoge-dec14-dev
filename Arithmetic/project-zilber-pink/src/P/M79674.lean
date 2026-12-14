import P.M65681
set_option autoImplicit false

noncomputable section
namespace w810138.w994896
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def w943200 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop :=
  ∀ N : ℕ, 0 < N → ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ K, 0 < K → K₀ ∣ K → ∃ Z, X K = (N : ℂ) • w646542 Z
def w488775 {a b : Type} (X : ℕ → Matrix a b ℂ) : Prop := ∃ D : ℕ, 0 < D ∧ ∀ K, ∃ Z, (D : ℂ) • X K = w646542 Z
section
variable {a b c : Type} {X X' : ℕ → Matrix a b ℂ} {Y : ℕ → Matrix b c ℂ}
theorem w612702 (A B : Matrix a b ℤ) : w646542 (A + B) = w646542 A + w646542 B := by ext; simp [w646542]
theorem w067803 (A B : Matrix a b ℤ) : w646542 (A - B) = w646542 A - w646542 B := by ext; simp [w646542]
theorem w544273 (A : Matrix a b ℤ) : w646542 (-A) = -w646542 A := by ext; simp [w646542]
theorem w177119 (n : ℤ) (A : Matrix a b ℤ) : w646542 (n • A) = (n : ℂ) • w646542 A := by ext; simp [w646542, -zsmul_eq_mul]
theorem w110250 [Fintype b] (A : Matrix a b ℤ) (B : Matrix b c ℤ) : w646542 (A * B) = w646542 A * w646542 B := by ext; simp [w646542, mul_apply]
theorem w999007 (A : Matrix a b ℤ) : w646542 Aᵀ = (w646542 A)ᵀ := rfl
theorem w943200.congr (h : w943200 X) (e : ∀ K, 0 < K → X' K = X K) : w943200 X' := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN; ⟨K₀, h0, fun K p q => e K p ▸ h K p q⟩
theorem w943200.add (h : w943200 X) (h' : w943200 X') : w943200 fun K => X K + X' K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h N hN
  obtain ⟨K₁, h1, h'⟩ := h' N hN
  refine ⟨K₀ * K₁, by positivity, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p ((Dvd.intro _ rfl).trans q)
  obtain ⟨Z', e'⟩ := h' K p ((Dvd.intro_left _ rfl).trans q)
  exact ⟨Z + Z', by rw [w612702, smul_add, ← e, ← e']⟩
theorem w943200.v480196 (h : w943200 X) : w943200 fun K => -X K := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨-Z, by rw [w544273, smul_neg, ← e]⟩⟩
theorem w943200.v121055 (h : w943200 X) (h' : w943200 X') : w943200 fun K => X K - X' K := (h.add h'.v480196).congr fun _ _ => sub_eq_add_neg _ _
theorem w943200.w942729 {a' b' : Type} (h : w943200 X) (f : a' → b' → a) (f' : a' → b' → b) :
    w943200 fun K => Matrix.of fun i j => X K (f i j) (f' i j) := fun N hN =>
  let ⟨K₀, h0, h⟩ := h N hN
  ⟨K₀, h0, fun K p q => let ⟨Z, e⟩ := h K p q; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by simp only [e]; rfl⟩⟩
theorem w943200.T (h : w943200 X) : w943200 fun K => (X K)ᵀ := h.w942729 (fun _ j => j) fun i _ => i
theorem w943200.v964276 (h : w943200 X) {D : ℕ} (hD : 0 < D) : w943200 fun K => (D : ℂ)⁻¹ • X K := fun N hN => by
  obtain ⟨K₀, h0, h⟩ := h (D * N) (by positivity)
  refine ⟨K₀, h0, fun K p q => (h K p q).imp fun Z e => ?_⟩
  beta_reduce
  rw [e, Nat.cast_mul, mul_smul, inv_smul_smul₀ (by exact_mod_cast hD.ne')]
theorem w943200.mul [Fintype b] (h : w943200 X) (h' : w488775 Y) : w943200 fun K => X K * Y K := fun N hN => by
  obtain ⟨D, hD, h'⟩ := h'
  obtain ⟨K₀, h0, h⟩ := h (N * D) (by positivity)
  refine ⟨K₀, h0, fun K p q => ?_⟩
  obtain ⟨Z, e⟩ := h K p q
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [e, w110250, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, mul_smul]⟩
theorem w488775.w942729 {a' b' : Type} (h : w488775 X) (f : a' → b' → a) (f' : a' → b' → b) :
    w488775 fun K => Matrix.of fun i j => X K (f i j) (f' i j) :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨Matrix.of fun i j => Z (f i j) (f' i j), by
    ext i j; exact congrFun (congrFun e _) _⟩⟩
theorem w488775.T (h : w488775 X) : w488775 fun K => (X K)ᵀ := h.w942729 (fun _ j => j) fun i _ => i
theorem w488775.w998765 [Fintype b] (h : w488775 X) (h' : w943200 Y) : w943200 fun K => X K * Y K :=
  (h'.T.mul h.T).T.congr fun K _ => by simp
theorem w569865 (Z : ℕ → Matrix a b ℤ) : w488775 fun K => w646542 (Z K) := ⟨1, one_pos, fun K => ⟨Z K, by simp⟩⟩
theorem w488775.add (h : w488775 X) (h' : w488775 X') : w488775 fun K => X K + X' K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨(D' : ℤ) • Z + (D : ℤ) • Z', by rw [w612702, w177119, w177119, ← e, ← e']; push_cast; module⟩
theorem w488775.v298397 (h : w488775 X) (k : ℕ → ℤ) : w488775 fun K => (k K : ℂ) • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D, h0, fun K => let ⟨Z, e⟩ := h K; ⟨k K • Z, by rw [w177119, ← e, smul_comm]⟩⟩
theorem w488775.v480196 (h : w488775 X) : w488775 fun K => -X K := by simpa using h.v298397 fun _ => -1
theorem w488775.v121055 (h : w488775 X) (h' : w488775 X') : w488775 fun K => X K - X' K := by simpa only [sub_eq_add_neg] using h.add h'.v480196
theorem w488775.v964276 (h : w488775 X) {E : ℕ} (hE : 0 < E) : w488775 fun K => (E : ℂ)⁻¹ • X K :=
  let ⟨D, h0, h⟩ := h
  ⟨D * E, by positivity, fun K => (h K).imp fun Z e => by
    rw [Nat.cast_mul, mul_smul, smul_inv_smul₀ (by exact_mod_cast hE.ne'), e]⟩
theorem w488775.mul [Fintype b] (h : w488775 X) (h' : w488775 Y) : w488775 fun K => X K * Y K := by
  obtain ⟨D, h0, h⟩ := h
  obtain ⟨D', h1, h'⟩ := h'
  refine ⟨D * D', by positivity, fun K => ?_⟩
  obtain ⟨Z, e⟩ := h K
  obtain ⟨Z', e'⟩ := h' K
  exact ⟨Z * Z', by simp only [w110250, ← e, ← e', Matrix.smul_mul, Matrix.mul_smul, Nat.cast_mul, smul_smul, mul_comm]⟩
theorem w563182 {A : Matrix a b ℂ} (h : w943200 fun K => A - X K) (h' : w488775 X) : w488775 fun _ => A := by
  obtain ⟨K, h0, h⟩ := h 1 one_pos
  obtain ⟨Z, e⟩ := h K h0 dvd_rfl
  obtain ⟨D, hD, h⟩ := h'.add (w569865 fun _ => Z)
  refine ⟨D, hD, fun _ => (h K).imp fun Z' e' => ?_⟩
  rw [← e', show A = X K + w646542 Z by simpa [sub_eq_iff_eq_add'] using e]
theorem w138995 {A B : ℕ → Matrix a b ℤ} (h : ∀ K, 0 < K → w028843 K (A K) (B K)) : w943200 fun K => w646542 (A K) - w646542 (B K) :=
  fun N hN => ⟨N, hN, fun K p q => by
    choose Z w512847 using fun i j => (Int.natCast_dvd_natCast.2 q).trans (h K p i j)
    exact ⟨Matrix.of Z, by beta_reduce; rw [← w067803]; ext i j; simp [w646542, w512847, -Matrix.sub_apply]⟩⟩
theorem w845623 {A B Z : Matrix a b ℤ} {N : ℕ} (h : w646542 A - w646542 B = (N : ℂ) • w646542 Z) : w028843 N A B := fun i j =>
  ⟨Z i j, Int.cast_injective (α := ℂ) (by simpa [w646542] using congrFun (congrFun h i) j)⟩
theorem w943200.v665726 {A : Matrix a b ℂ} (h : w943200 fun _ => A) : A = 0 := by
  obtain ⟨K, h0, h1⟩ := h 1 one_pos
  obtain ⟨Z, rfl⟩ := h1 K h0 dvd_rfl
  ext i j
  have : Z i j = 0 := w037051 fun N hN => by
    obtain ⟨K, h0, h1⟩ := h N hN
    obtain ⟨Z', e⟩ := h1 K h0 dvd_rfl
    exact ⟨Z' i j, Int.cast_injective (α := ℂ) (by simpa [w646542] using congrFun (congrFun e i) j)⟩
  simp [w646542, this]
end

def w824036 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ w223361 : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) : Prop :=
  ∀ (N : ℕ) (y p q : ι → ℂ) (a b : ℂ), 0 < N → w492462 y → w492462 p → w492462 q → w508730 Ω σ Θ w223361 u (2 * N) y p a →
    w508730 Ω σ Θ w223361 u (2 * N) y q b → ∃ v ∈ w091238 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * v407895 Ω v p))
omit [DecidableEq ρ] in
theorem w218037 (p q : Matrix ι ρ ℂ) (m : ρ → ℂ) : m ⬝ᵥ (pᵀ * w871141 Ω * q) *ᵥ m = v407895 Ω (p *ᵥ m) (q *ᵥ m) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, v407895]
theorem w225939 {χ₁ χ₂ w426847 w586010 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' w426446 : Matrix ι ι ℝ} {w700772 w938284 w036907 w059693 : (ι → ℂ) → ℂ}
    {u₁ w188269 : ℕ → Matrix ι ι ℤ} (D₁ : w194980 Ω χ₁ J₁ w700772) (D₂ : w194980 Ω χ₂ J₂ w938284) (D₁' : w194980 Ω w426847 J₁' w036907)
    (D₂' : w194980 Ω w586010 w426446 w059693) (h₁ : w568688 Ω σ w700772 w036907 u₁) (h₂ : w568688 Ω σ w938284 w059693 w188269) {κ₁ κ₂ : ℂ}
    (v₁ : Val σ w700772 w036907 u₁ κ₁) (v₂ : Val σ w938284 w059693 w188269 κ₂) (w145165 : w824036 Ω σ w938284 w059693 w188269) {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (w513829 : w093127 A * J₁ = J₂ * w093127 A) (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → w217210 N (w188269 N * A) (A' * u₁ N)) {v v' w w' b : Matrix ι ρ ℂ} {s s' t t' c : Matrix ρ ρ ℂ}
    {γ β : Matrix ι ι ℂ} (hγ : γ = (D : ℂ)⁻¹ • w871141 A) (hβ : β = (D : ℂ)⁻¹ • w871141 A') (w197432 : w178482 v') (w278189 : w178482 w) (w641249 : w178482 w')
    (hb : w488775 fun _ => b) (hc : w488775 fun _ => c) (hw : w = γ * v + b)
    (ht : ∀ m, m ⬝ᵥ t *ᵥ m = m ⬝ᵥ (s + c - bᵀ * w871141 Ω * (γ * v)) *ᵥ m) {k : ℕ → ℤ}
    (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) {B B' : ℕ → Matrix ι ρ ℤ} {C C' : ℕ → Matrix ρ ρ ℤ}
    (l₁ : w325772 Ω σ w700772 w036907 u₁ κ₁ v v' s s' B C) (l₂ : w325772 Ω σ w938284 w059693 w188269 κ₂ w w' t t' B' C') {Δ : ℕ → Matrix ρ ρ ℂ}
    (hΔ : ∀ K, Δ K = t' - s' + (w' - β * v')ᵀ * w871141 Ω * (β * (v' - w646542 (B K))) + w646542 (C K) +
      (w646542 (B' K))ᵀ * w871141 Ω * (w871141 (w188269 K) * b) - (k K : ℂ) • c - w646542 (C' K)) :
    (w943200 fun K => w' - β * v' - (w646542 (B' K) + w871141 (w188269 K) * b - β * w646542 (B K))) ∧ w943200 fun K => Δ K + (Δ K)ᵀ := by
  obtain ⟨N₀, h0, H⟩ := w435907 D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ hD hA w513829 hB link
  obtain ⟨d, hd, hb⟩ := hb
  obtain ⟨d', hd', hc⟩ := hc
  obtain ⟨b₀, hb⟩ := hb 0
  obtain ⟨c₀, hc⟩ := hc 0
  have F := D₁.form
  have sβ := w049528 hD hB
  rw [← hβ] at sβ
  have rβ : w178482 β := fun i j => by simp [hβ, w899086]
  have main : ∀ N K : ℕ, 0 < N → 0 < K → 2 * (2 * (N * (d * d')) * N₀) ^ 2 ∣ K → ∀ m, (N : ℂ) • m ∈ w091238 ρ →
      (∃ l ∈ w091238 ι, (w' - β * v' - (w646542 (B' K) + w871141 (w188269 K) * b - β * w646542 (B K))) *ᵥ m = (N : ℂ) • l) ∧
        ex (m ⬝ᵥ Δ K *ᵥ m / 2) = 1 := fun N K hN hK w672845 m hm => by
    have z : ∀ {a : Type} (x : Matrix a ρ ℂ) (x₀) (e e' : ℕ), (e : ℂ) • x = w646542 x₀ →
        ((N * (e * e') : ℕ) : ℂ) • x *ᵥ m ∈ w091238 a := fun x x₀ e e' h => by
      have := w841239 e' (w150065 x₀ hm)
      rw [← h, smul_mulVec, smul_smul, smul_smul] at this
      convert this using 2; push_cast; ring
    have w965372 := z b b₀ d d' hb
    have zc := z c c₀ d' d hc
    rw [mul_comm d'] at zc
    have hM : 0 < N * (d * d') := by positivity
    have w225860 : N ∣ N * (d * d') := Dvd.intro _ rfl
    generalize N * (d * d') = M at *
    replace hm := w449390 w225860 hm
    have d2 : 2 * (2 * M) ^ 2 ∣ K := (w963092 (Dvd.intro _ rfl)).trans w672845
    have d1 : M ∣ 2 * M := Dvd.intro_left _ rfl
    have w517237 := w276576.v153280 ⟨M, hM, hm⟩
    have p1 := (H (2 * M) _ _ _ (by omega) (l₁ _ K hK w672845 m (w449390 (d1.mul_right _) hm))).v159054 h₂ F (by omega)
      (w449390 d1 w965372)
    obtain ⟨ν, hν, w475920⟩ := (h₂.w555095 _ _ hK d2).w507286 (w963092 d1) w965372
    have w476996 := w866382 (w188269 (2 * (2 * M) ^ 2)) w965372
    rw [← smul_mulVec, ← smul_mulVec, ← hγ, ← hβ, mulVec_mulVec m γ, ← add_mulVec, ← hw] at p1
    obtain ⟨l, hl, e1, e2⟩ := w145165 M _ _ _ _ _ hM (w278189.v821038 w517237) ((rβ.v821038 ((w197432.v121055 (w989538 _)).v821038 w517237)).add (w276576.v153280 ⟨M, hM, w476996⟩))
      ((w641249.v121055 (w989538 _)).v821038 w517237) p1 (l₂ _ K hK d2 m (w449390 d1 hm))
    have w910328 := w150065 (B' K) hm
    obtain ⟨n₁, h1⟩ := w351397 Ω hl w910328
    obtain ⟨n₂, h2⟩ := w351397 Ω hl w476996
    obtain ⟨n₃, h3⟩ := w351397 Ω hν w910328
    have s1 : σ (ex (m ⬝ᵥ t *ᵥ m / 2)) = σ (ex (m ⬝ᵥ s *ᵥ m / 2)) * ex (k K * (m ⬝ᵥ c *ᵥ m) / 2) *
        σ (ex (-v407895 Ω (b *ᵥ m) ((γ * v) *ᵥ m) / 2)) := by
      rw [← w033760 hK ((w963092 d1).trans d2) (hk K hK) hm zc, ← map_mul, ← map_mul, ← w958366, ← w958366, ht, sub_mulVec,
        add_mulVec, dotProduct_sub, dotProduct_add, w218037]
      congr 2; ring
    have alg : ∀ {E E' G H I a a' : ℂ}, a ≠ 0 → a' ≠ 0 →
        κ₂ * ex E / (a * ex I * a') = κ₁ * ex E' / a * κ₂ / κ₁ * ex G / a' * ex H → ex E = ex (E' + G + H + I) :=
      fun {E E' G H I a a'} p q h => by
        have := w714227 I
        have := v₁.1
        have := v₂.1
        simp only [w958366]; field_simp at h; linear_combination h
    rw [s1] at e2
    obtain ⟨n, hn⟩ := w623490 (alg ((map_ne_zero σ).2 (w714227 _)) ((map_ne_zero σ).2 (w714227 _)) e2)
    have w802905 : v407895 Ω (w646542 (B K) *ᵥ m) (v' *ᵥ m) = v407895 Ω (β *ᵥ w646542 (B K) *ᵥ m) (β *ᵥ v' *ᵥ m) := by rw [w550969, sβ, v407895]
    rw [w802905] at hn
    simp only [hΔ, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, w218037] at hn e1 ⊢
    simp only [← mulVec_mulVec, sub_mulVec, mulVec_sub] at hn e1 ⊢
    rw [sub_eq_iff_eq_add.1 e1] at hn ⊢
    rw [w475920] at hn h2 ⊢
    generalize β *ᵥ v' *ᵥ m = V at *
    generalize β *ᵥ w646542 (B K) *ᵥ m = X at *
    generalize w646542 (B' K) *ᵥ m = Y at *
    generalize w871141 (w188269 K) *ᵥ b *ᵥ m = Z at *
    obtain ⟨e, rfl⟩ := w225860
    refine ⟨⟨_, w841239 (2 * e) (add_mem hl hν), by push_cast; module⟩, (w001669 (n + n₁ - n₂ + n₃) ?_).trans w287139⟩
    have c1 := F.v473848 Y l
    have c2 := F.v473848 Y ν
    have w915672 := F.self Y
    have w905775 := F.self X
    simp only [v407895, mulVec_add, mulVec_sub, mulVec_smul, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hn h1 h2 h3 c1 c2 w915672 w905775 ⊢
    push_cast at hn h1 h2 h3 ⊢
    linear_combination hn + h1 - h2 + h3 - N * e * c1 - N * e * c2 - w915672 / 2 + w905775 / 2
  refine ⟨fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩,
    fun N hN => ⟨2 * (2 * (N * (d * d')) * N₀) ^ 2, by positivity, fun K hK hd => ?_⟩⟩
  · choose l hl e using fun j => (main N K hN hK hd _ (w841239 N (w854902 (Pi.single j 1)))).1
    choose z hz using hl
    refine ⟨(Matrix.of z)ᵀ, ?_⟩
    ext i j
    have := congrFun (e j) i
    rw [← hz] at this
    simpa [mulVec, dotProduct, w252276, Pi.single_apply, w646542] using this
  · choose z hz using w925847 hN fun m hm => (main N K hN hK hd m hm).2
    exact ⟨(2 : ℤ) • Matrix.of z, by ext i j; simp [w646542, hz, -zsmul_eq_mul]; ring⟩

def w792351 (Ω : Matrix ι ι ℤ) (γ : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ) : w654583 ι ρ ℂ :=
  w101995 γ b (-(bᵀ * w871141 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * w871141 Ω * b))
omit [DecidableEq ι] in
theorem w638834 {R : Type} [CommRing R] (a a' : Matrix ι ι R) (b b' : Matrix ι ρ R) (q q' : Matrix ρ ι R) (k k' : R)
    (c c' : Matrix ρ ρ R) : w101995 a b q k c * w101995 a' b' q' k' c' =
      w101995 (a * a') (a * b' + b) (q * a' + k • q') (k * k') (q * b' + k • c' + c) := by
  ext (i | i | i) (j | j | j) <;> simp [w101995, mul_apply, one_apply, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem w899788 {a a' : ℕ → Matrix ι ι ℂ} {b b' : ℕ → Matrix ι ρ ℂ} {q q' : ℕ → Matrix ρ ι ℂ} {k : ℕ → ℂ}
    {c c' : ℕ → Matrix ρ ρ ℂ} (h1 : w943200 fun K => a K - a' K) (h2 : w943200 fun K => b K - b' K) (h3 : w943200 fun K => q K - q' K)
    (h4 : w943200 fun K => c K - c' K) :
    w943200 fun K => w101995 (a K) (b K) (q K) (k K) (c K) - w101995 (a' K) (b' K) (q' K) (k K) (c' K) := fun N hN => by
  obtain ⟨K₁, p1, h1⟩ := h1 N hN
  obtain ⟨K₂, p2, h2⟩ := h2 N hN
  obtain ⟨K₃, w042049, h3⟩ := h3 N hN
  obtain ⟨w241775, w182631, h4⟩ := h4 N hN
  refine ⟨K₁ * K₂ * (K₃ * w241775), by positivity, fun K p d => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K p (((Dvd.intro _ rfl).mul_right _).trans d)
  obtain ⟨Z₂, e2⟩ := h2 K p (((Dvd.intro_left _ rfl).mul_right _).trans d)
  obtain ⟨Z₃, w694113⟩ := h3 K p (((Dvd.intro _ rfl).mul_left _).trans d)
  obtain ⟨w044940, w033666⟩ := h4 K p (((Dvd.intro_left _ rfl).mul_left _).trans d)
  refine ⟨fromBlocks Z₁ (fromCols 0 Z₂) (fromRows Z₃ 0) (fromBlocks 0 w044940 0 0), ?_⟩
  ext (i | i | i) (j | j | j) <;> first
    | exact congrFun (congrFun e1 i) j | exact congrFun (congrFun e2 i) j | exact congrFun (congrFun w694113 i) j
    | exact congrFun (congrFun w033666 i) j | simp [w101995, w646542]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem w178098 {a : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {q : ℕ → Matrix ρ ι ℂ} {c : ℕ → Matrix ρ ρ ℂ}
    (h1 : w488775 a) (h2 : w488775 b) (h3 : w488775 q) (h4 : w488775 c) : w488775 fun K => w101995 (a K) (b K) (q K) 1 (c K) := by
  obtain ⟨K₁, p1, h1⟩ := h1
  obtain ⟨K₂, p2, h2⟩ := h2
  obtain ⟨K₃, w042049, h3⟩ := h3
  obtain ⟨w241775, w182631, h4⟩ := h4
  refine ⟨K₁ * K₂ * K₃ * w241775, by positivity, fun K => ?_⟩
  obtain ⟨Z₁, e1⟩ := h1 K
  obtain ⟨Z₂, e2⟩ := h2 K
  obtain ⟨Z₃, w694113⟩ := h3 K
  obtain ⟨w044940, w033666⟩ := h4 K
  simp only [← Matrix.ext_iff, w646542, map_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 w694113 w033666
  refine ⟨fromBlocks ((K₂ * K₃ * w241775 : ℤ) • Z₁) (fromCols 0 ((K₁ * K₃ * w241775 : ℤ) • Z₂)) (fromRows ((K₁ * K₂ * w241775 : ℤ) • Z₃) 0)
    (fromBlocks (diagonal fun _ => K₁ * K₂ * K₃ * w241775) ((K₁ * K₂ * K₃ : ℤ) • w044940) 0 (diagonal fun _ => K₁ * K₂ * K₃ * w241775)), ?_⟩
  ext (i | i | i) (j | j | j) <;> simp [w101995, w646542, -zsmul_eq_mul, ← e1, ← e2, ← w694113, ← w033666, one_apply, diagonal_apply] <;> ring
theorem w741317 (Z : ℕ → Matrix ι ι ℤ) : w488775 fun K => w871141 (Z K) := w569865 Z
theorem w599064 {γ : ℕ → Matrix ι ι ℂ} {b : ℕ → Matrix ι ρ ℂ} {c : ℕ → Matrix ρ ρ ℂ} (h1 : w488775 γ) (h2 : w488775 b) (h3 : w488775 c) :
    w488775 fun K => w792351 Ω (γ K) (b K) (c K) :=
  w178098 h1 h2 ((h2.T.mul (w741317 fun _ => Ω)).mul h1).v480196
    (h3.v121055 (by simpa using ((h2.T.mul (w741317 fun _ => Ω)).mul h2).v964276 two_pos))
theorem w902096.w942729 {Θ w223361 : (ι → ℂ) → ℂ} {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → w654583 ι ρ ℤ}
    (M : w902096 Ω σ Θ w223361 v v' s s' U) (F : w042895 Ω) {k : ℕ → ℤ} (hk : ∀ K : ℕ, 0 < K → σ (ex (1 / K)) = ex (k K / K)) :
    (w943200 fun K => w871141 (U K) - w101995 (w871141 (U K).toBlocks₁₁) (w646542 (w603971 (U K)))
      (-((w646542 (w603971 (U K)))ᵀ * w871141 Ω * w871141 (U K).toBlocks₁₁)) (k K) (w646542 (w184759 (U K)))) ∧
    (w943200 fun K => (w871141 (U K).toBlocks₁₁)ᵀ * w871141 Ω * w871141 (U K).toBlocks₁₁ - (k K : ℂ) • w871141 Ω) ∧
    w943200 fun K => w646542 (w184759 (U K)) - (w646542 (w184759 (U K)))ᵀ + (w646542 (w603971 (U K)))ᵀ * w871141 Ω * w646542 (w603971 (U K)) := by
  choose! l a b c d using fun K (hK : 0 < K) => M.w086941 F hK
  have e := fun K hK => w873483 hK ((a K hK).symm.trans (hk K hK))
  refine ⟨(w138995 (B := fun K => w447294 Ω _ _ (k K) _) fun K hK => w545402.2 ((w545402.1 (b K hK)).trans ?_)).congr
    fun K _ => by rw [← w032101]; rfl, (w138995 (B := fun K => k K • Ω) fun K hK =>
      w545402.2 ((w545402.1 (c K hK)).trans ?_)).congr fun K _ => by rw [w110250, w110250, w177119]; rfl,
    (w138995 d).congr fun K _ => by rw [w067803, w544273, w110250, w110250, sub_neg_eq_add]; rfl⟩
  · simp only [w447294, w256488, w280617, eq_intCast, e K hK]
  · rw [w105036, w105036, e K hK]
theorem w121750 {χ₁ χ₂ w426847 w586010 : (ι → ℤ) → ℂ} {J₁ J₂ J₁' w426446 : Matrix ι ι ℝ} {w700772 w938284 w036907 w059693 : (ι → ℂ) → ℂ}
    (D₁ : w194980 Ω χ₁ J₁ w700772) (D₂ : w194980 Ω χ₂ J₂ w938284) (D₁' : w194980 Ω w426847 J₁' w036907) (D₂' : w194980 Ω w586010 w426446 w059693)
    (F₂ : w930055 Ω w938284) (F₂' : w930055 Ω w059693) {v v' w w' b b' : Matrix ι ρ ℂ} {s s' t t' c c' : Matrix ρ ρ ℂ}
    {U₁ U₂ : ℕ → w654583 ι ρ ℤ} (M₁ : w902096 Ω σ w700772 w036907 v v' s s' U₁) (M₂ : w902096 Ω σ w938284 w059693 w w' t t' U₂)
    {A A' : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D) (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (w513829 : w093127 A * J₁ = J₂ * w093127 A)
    (hB : A'ᵀ * Ω * A' = ((D : ℤ) ^ 2) • Ω)
    (link : ∀ N, 0 < N → w217210 N ((U₂ N).toBlocks₁₁ * A) (A' * (U₁ N).toBlocks₁₁)) {γ β : Matrix ι ι ℂ}
    (hγ : γ = (D : ℂ)⁻¹ • w871141 A) (hβ : β = (D : ℂ)⁻¹ • w871141 A') (w197432 : w178482 v') (w278189 : w178482 w) (w641249 : w178482 w')
    (hb : w488775 fun _ => b) (hc : w488775 fun _ => c) (sc : c.IsSymm) (sc' : c'.IsSymm) (hw : w = γ * v + b)
    (ht : t = s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * w871141 Ω * b - bᵀ * w871141 Ω * (γ * v)))) (hw' : w' = β * v' + b')
    (ht' : t' = s' + (c' + (2 : ℂ)⁻¹ • ((β * v')ᵀ * w871141 Ω * b' - b'ᵀ * w871141 Ω * (β * v')))) :
    (w488775 fun _ => b') ∧ (w488775 fun _ => c') ∧ w943200 fun K => w871141 (U₂ K) * w792351 Ω γ b c - w792351 Ω β b' c' * w871141 (U₁ K) := by
  have F := D₁.form
  obtain ⟨κ₁, V₁⟩ := M₁.am.val
  obtain ⟨κ₂, V₂⟩ := M₂.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M₁.v858588 D₁' V₁
  obtain ⟨v₂, h₂, l₂⟩ := M₂.v858588 D₂' V₂
  choose! k hk using fun K (hK : 0 < K) => w405044 σ hK
  have S : w428393 Ω σ w938284 w059693 _ κ₂ := ⟨⟨_, _, D₂⟩, ⟨_, _, D₂'⟩, h₂, v₂, F₂, F₂'⟩
  obtain ⟨e₃, w534402⟩ := w225939 D₁ D₂ D₁' D₂' h₁ h₂ v₁ v₂ (fun N _ _ _ _ _ hN => S.v584265 hN) hD hA w513829 hB link hγ hβ w197432 w278189 w641249
    hb hc hw (fun m => by
      simp only [ht, add_mulVec, sub_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, w218037,
        smul_eq_mul]
      linear_combination (1 / 2) * F.v473848 (b *ᵥ m) ((γ * v) *ᵥ m)) hk l₁ l₂ fun _ => rfl
  obtain ⟨n₁, -, f₁⟩ := M₁.w942729 F hk
  obtain ⟨n₂, e₄, f₂⟩ := M₂.w942729 F hk
  have e₁ : w943200 fun K => w871141 (U₂ K).toBlocks₁₁ * γ - β * w871141 (U₁ K).toBlocks₁₁ :=
    ((w138995 link).v964276 hD).congr fun K _ => by rw [hγ, hβ, w110250, w110250, smul_sub, mul_smul_comm, smul_mul_assoc]; rfl
  have w994206 : w488775 fun _ : ℕ => γ := hγ ▸ (w741317 fun _ => A).v964276 hD
  have w591022 : w488775 fun _ : ℕ => β := hβ ▸ (w741317 fun _ => A').v964276 hD
  have sβ : ∀ {a : Type} (Z : Matrix ι a ℂ), βᵀ * (w871141 Ω * (β * Z)) = w871141 Ω * Z := fun Z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hβ, w049528 hD hB]
  have hO : (w871141 Ω)ᵀ = -w871141 Ω := by rw [← w425287, F.w313531, map_neg]
  have w635820 := w741317 fun _ => Ω
  have bu := w741317 fun K => (U₁ K).toBlocks₁₁
  have w091210 := w741317 fun K => (U₂ K).toBlocks₁₁
  have w034423 := w569865 fun K => w603971 (U₁ K)
  have w397505 := w569865 fun K => w603971 (U₂ K)
  have w932599 := w569865 fun K => w184759 (U₁ K)
  have w208379 := w569865 fun K => w184759 (U₂ K)
  simp only [hw', ht', add_sub_cancel_left] at e₃ w534402
  have w858668 := w397505.add (w091210.mul hb)
  have w518684 := w563182 e₃ (w858668.v121055 (w591022.mul w034423))
  have w607072 := w518684.add (w591022.mul w034423)
  have w618849 : w943200 fun K => (-((w646542 (w603971 (U₂ K)))ᵀ * w871141 Ω * w871141 (U₂ K).toBlocks₁₁) * b +
      (k K : ℂ) • (c - (2 : ℂ)⁻¹ • (bᵀ * w871141 Ω * b)) + w646542 (w184759 (U₂ K))) -
      (-(b'ᵀ * w871141 Ω * β) * w646542 (w603971 (U₁ K)) + (1 : ℂ) • w646542 (w184759 (U₁ K)) + (c' - (2 : ℂ)⁻¹ • (b'ᵀ * w871141 Ω * b'))) :=
    ((((((w534402.v121055 ((e₃.T.mul w635820).mul w607072)).v121055 ((w858668.T.mul w635820).w998765 e₃)).add f₁).v121055 f₂).v121055
      ((hb.T.w998765 e₄).mul hb)).v964276 two_pos).v480196.congr fun K _ => by
      simp only [transpose_add, transpose_sub, transpose_mul, transpose_smul, transpose_transpose, hO, sc.eq, sc'.eq,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc, sβ, Nat.cast_ofNat]
      module
  have w755921 : ∀ {X : ℕ → Matrix ρ ρ ℂ}, w488775 X → w488775 fun K => (2 : ℂ)⁻¹ • X K := fun h => by simpa using h.v964276 two_pos
  have w756057 : w488775 fun _ : ℕ => c' := w563182 (w618849.v480196.congr fun K _ => by module)
    (((((((w397505.T.mul w635820).mul w091210).v480196.mul hb).add ((hc.v121055 (w755921 ((hb.T.mul w635820).mul hb))).v298397 k)).add w208379).v121055
      ((((w518684.T.mul w635820).mul w591022).v480196.mul w034423).add w932599)).add (w755921 ((w518684.T.mul w635820).mul w518684)))
  refine ⟨w518684, w756057, (((n₂.mul (w599064 w994206 hb hc)).v121055 ((w599064 w591022 w518684 w756057).w998765 n₁)).add (w899788 (k := fun K => k K) e₁
    (e₃.v480196.congr fun K _ => ?_) ((((((e₃.T.mul w635820).mul w591022).mul bu).v121055 ((w858668.T.mul w635820).w998765 e₁)).add
      ((hb.T.w998765 e₄).mul w994206)).congr fun K _ => ?_) w618849)).congr fun K _ => by
      rw [sub_mul, mul_sub, w792351, w792351, w638834, w638834, mul_one, one_mul, sub_sub_sub_comm, sub_add_cancel]⟩
  · module
  · simp only [transpose_add, transpose_sub, transpose_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, sβ]
    module

end w810138.w994896
