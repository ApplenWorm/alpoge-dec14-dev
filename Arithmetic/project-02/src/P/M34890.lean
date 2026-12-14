import P.M80041

section

namespace w277889

structure w056197 (σ α β δ S : Type) [Fintype σ] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → δ → ℂ
  denominator : σ →₀ ℕ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  w633720 : reduced ⊆ domain
  w270036 : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  w102492 : ∀ s a, ∃ B, w787938 domain B fun ξ => base s ξ a
  w158924 :
    ∀ s b, ∃ B, w787938 domain B fun ξ => w759223 denominator ξ * fibre s ξ b
  w400264 :
    ∀ s j, ∃ B, w787938 domain B fun ξ => w759223 denominator ξ ^ m * form s ξ j
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ w005195 ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
    base s ξ = c • base s' w005195 ∧
    fibre s ξ = d • fibre s' w005195 ∧ form s ξ = (c ^ k * d ^ m) • form s' w005195
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ w005195 ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
    base s ξ = c • base s' w005195 ∧
    fibre s ξ = d • fibre s' w005195 ∧ form s ξ = (c ^ k * d ^ m) • form s' w005195
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ∀ j, ‖form s ξ j‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  w232633 : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

namespace w056197

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype γ] {k m : ℕ} (X : w056197 σ α β δ S k m)

def w155511 (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.base s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def w885911 (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖X.form s ξ j‖

noncomputable def w993968 (χ : γ → α) (e n : ℕ) (s : S) (ξ : σ → ℂ) (o : (Bool ⊕ δ) × α × β) : ℂ :=
  w759223 X.denominator ξ ^ (m * e + 1) * (X.base s ξ o.2.1 * X.fibre s ξ o.2.2 *
    o.1.elim (fun b =>
      (bif b then (∏ c, X.base s ξ (χ c)) * X.base s ξ o.2.1 ^ n else X.base s ξ o.2.1 ^ (k * e)) *
      X.fibre s ξ o.2.2 ^ (m * e)) fun j => X.form s ξ j ^ e)

structure v686540 [Fintype α] [Fintype β] [Fintype δ] [Fintype S] (A : ℕ) : Prop where
  card : Fintype.card σ ≤ A ∧ Fintype.card α ≤ A ∧ Fintype.card β ≤ A ∧ Fintype.card δ ≤ A ∧
    Fintype.card S ≤ A
  degree : X.denominator.degree ≤ A
  base : ∀ s a, w787938 X.domain A fun ξ => X.base s ξ a
  fibre : ∀ s b, w787938 X.domain A fun ξ => w759223 X.denominator ξ * X.fibre s ξ b
  form : ∀ s j, w787938 X.domain A fun ξ => w759223 X.denominator ξ ^ m * X.form s ξ j
  upper : ∀ ξ ∈ X.reduced, ∀ B : ℕ, A ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ X.domain ∧
    ∀ s,
    (∀ a, ‖X.base s (fun j => ξ j + t) a‖ ≤ A) ∧ (∀ b, ‖X.fibre s (fun j => ξ j + t) b‖ ≤ A) ∧
      ∀ l, ‖X.form s (fun j => ξ j + t) l‖ ≤ A

end w056197

end w277889

end

namespace w277889

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype S] {k m : ℕ}
  (X : w056197 σ α β δ S k m) {χ : γ → α} {e n : ℕ} {r t : ℝ}

private theorem w546417 (d : σ →₀ ℕ) (ξ : σ → ℂ) : w759223 d ξ ≠ 0 :=
  Complex.exp_ne_zero _

private theorem w770821 {H : Set (σ → ℂ)} {F : (σ → ℂ) → ℂ} (h : ∃ B,
    w787938 H B F)
    (hH : IsOpen H) {ξ : σ → ℂ} (hξ : ξ ∈ H) (v : σ → ℂ) :
      DifferentiableAt ℂ (fun t : ℂ => F (ξ + t • v)) 0 := by
  obtain ⟨B, a, ha, -⟩ := h
  exact DifferentiableAt.comp (g := F) 0 (by
    simpa using (ha.v950055 hH ξ hξ).differentiableAt) (by fun_prop)

private theorem w117099 {G f : ℂ → ℂ} {c : ℂ} (hG : DifferentiableAt ℂ G 0)
    (w400965 : G 0 ≠ 0)
    (hf : DifferentiableAt ℂ f 0) (h : HasDerivAt (fun t => G t * f t) (c * (G 0 * f 0)) 0) :
    HasDerivAt f ((c - deriv G 0 / G 0) * f 0) 0 := by
  have e := (hG.hasDerivAt.fun_mul hf.hasDerivAt).unique h
  convert hf.hasDerivAt using 1
  field_simp
  linear_combination -e

omit [Fintype S] in
private theorem w056197.w763626 (hl : X.w885911 r) :
    ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced,
    ‖w759223 X.denominator ξ‖ ^ (m * e + 1) * (c * Real.exp (-(e * r * X.size ξ))) ≤
      ‖X.w993968 χ e n s ξ ∘ Prod.map .inr id‖ := by
  obtain ⟨c, hc, w865349⟩ := hl
  refine ⟨c ^ e / 4, by positivity, fun s ξ hξ => ?_⟩
  obtain ⟨j, hj⟩ := w865349 s ξ hξ
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (norm_le_pi_norm _ (j, a, b))
  simp only [Function.comp, Prod.map, id, w056197.w993968, Sum.elim_inr, norm_mul, norm_pow]
  have : c ^ e / 4 * Real.exp (-(e * r * X.size ξ)) = 1 / 2 * (1 / 2) *
    (c * Real.exp (-(r * X.size ξ))) ^ e := by
    rw [mul_pow, ← Real.exp_nat_mul, show (e : ℝ) * -(r * X.size ξ) = -(e * r * X.size ξ) by ring]
    ring
  rw [this]
  gcongr

omit [Fintype α] [Fintype β] [Fintype δ] [Fintype S] in
private theorem w056197.w305858 (hχ : X.w155511 χ t) (u : α × β) :
    ∃ D : ℝ, ∀ s, ∀ ξ ∈ X.reduced,
    ‖X.w993968 χ e n s ξ (.inl true, u)‖ ≤
      ‖w759223 X.denominator ξ‖ ^ (m * e + 1) * (D * Real.exp (-(t * X.size ξ))) := by
  classical
  obtain ⟨A, hA⟩ := hχ
  obtain ⟨R, C, U, sub, -, -, hC⟩ := X.upper
  refine ⟨C * C * (A * max C 1 ^ Fintype.card γ * C ^ n * C ^ (m * e)), fun s ξ hξ => ?_⟩
  obtain ⟨c, hc⟩ := hA s ξ hξ
  obtain ⟨h1, h2, -⟩ := hC s ξ (sub hξ)
  have h3 : ‖∏ d ∈ Finset.univ.erase c, X.base s ξ (χ d)‖ ≤ max C 1 ^ Fintype.card γ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun d _ =>
      (h1 (χ d)).trans (le_max_left C 1)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (le_max_right _ _) (Finset.card_le_univ _)
  have h4 := h1 u.1
  have h5 := h2 u.2
  have w911673 := (norm_nonneg _).trans hc
  have h7 := (norm_nonneg _).trans h4
  simp only [w056197.w993968, Sum.elim_inl, Bool.cond_true]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c)]
  simp only [norm_mul, norm_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ C * C * (A * Real.exp (-(t * X.size ξ)) * max C 1 ^ Fintype.card γ * C ^ n *
          C ^ (m * e)) := by gcongr
    _ = _ := by ring

theorem w056197.w786502 (hl : X.w885911 r) {B : ℕ} {Y : System σ _ S B}
    (hr : Y.reduced = X.reduced)
    (w573381 : Y.value = X.w993968 χ e n) : Y.w332782 (Prod.map .inr id) := by
  intro s ξ hξ c v h
  rw [hr] at hξ
  rw [w573381] at h
  obtain ⟨c₀, hc₀, w865349⟩ := hl
  obtain ⟨j, hj⟩ := w865349 s ξ hξ
  obtain ⟨⟨a₀, ha⟩, b₀, hb⟩ := X.lower s ξ hξ
  have mem := X.w633720 hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  have w277002 : X.fibre s ξ b₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hb)
  have w271445 : X.form s ξ j ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hj)
  have ne := w546417 X.denominator
  have w544493 : DifferentiableAt ℂ (fun t : ℂ => w759223 X.denominator (ξ + t • v)) 0 := by
    unfold w759223
    fun_prop
  have dA (a) : DifferentiableAt ℂ (fun t : ℂ => X.base s (ξ + t • v) a) 0 :=
    w770821 (X.w102492 s a) X.isOpen mem v
  have w187344 (b) : DifferentiableAt ℂ (fun t : ℂ => X.fibre s (ξ + t • v) b) 0 := by
    simpa only [mul_div_cancel_left₀ _ (ne _)] using
      (w770821 (X.w158924 s b) X.isOpen mem v).fun_div w544493 (ne _)
  have w506766 : DifferentiableAt ℂ (fun t : ℂ => X.form s (ξ + t • v) j) 0 := by
    simpa only [mul_div_cancel_left₀ _ (pow_ne_zero m (ne _))] using
      (w770821 (X.w400264 s j) X.isOpen mem v).fun_div (w544493.fun_pow m)
        (pow_ne_zero m (ne _))
  have w327731 := (w544493.fun_pow (m * e + 1)).fun_mul (w506766.fun_pow e)
  have hA (a) := w117099 (c := c) (w327731.fun_mul (w187344 b₀)) (by
    simp [ne, w271445, w277002]) (dA a) (by
    convert h (j, a, b₀) using 2 <;>
    · simp [w056197.w993968]
      ring)
  have hB (b) := w117099 (c := c) (w327731.fun_mul (dA a₀)) (by
    simp [ne, w271445, a0]) (w187344 b) (by
    convert h (j, a₀, b) using 2 <;>
    · simp [w056197.w993968]
      ring)
  simp only [zero_smul, add_zero] at hA hB
  exact X.w232633 s ξ hξ _ _ v hA hB

theorem w056197.w919549 (hχ : X.w155511 χ t) (hl : X.w885911 r) (he : e * r < t)
    {B : ℕ}
    {Y : System σ _ S B} (hd : Y.domain = X.domain) (hr : Y.reduced = X.reduced)
      (w573381 : Y.value = X.w993968 χ e n)
    (u : α × β) : Y.w685947 (Prod.map .inr id) (.inl true, u) := by
  intro s ε hε
  obtain ⟨c, hc, low⟩ := X.w763626 (χ := χ) (e := e) (n := n) hl
  obtain ⟨D, up⟩ := X.w305858 (e := e) (n := n) hχ u
  obtain ⟨K, hK, sub, mem⟩ := X.compact (D / (ε * c) / (t - e * r))
  have pos (ξ) : 0 < ‖w759223 X.denominator ξ‖ ^ (m * e + 1) :=
    pow_pos (norm_pos_iff.2 (w546417 _ _)) _
  refine ⟨K, hK, hd ▸ sub, fun ξ hξ h0 => ?_, fun ξ hξ h => ?_⟩
  · obtain ⟨s', w005195, w474137, a, ha, h⟩ := Y.reduce s ξ (hd ▸ sub hξ)
    have h1 := low s' w005195 (hr ▸ w474137)
    have h2 : Y.value s' w005195 ∘ Prod.map Sum.inr id = 0 := by
      rw [h] at h0
      exact (smul_eq_zero_iff_right ha).1 h0
    rw [← w573381, h2, norm_zero] at h1
    exact absurd h1 (not_le.2 (mul_pos (pos _) (by positivity)))
  · rw [hr] at hξ
    rw [w573381] at h
    refine mem ξ hξ ?_
    have h0 := ((mul_le_mul_of_nonneg_left (low s ξ hξ) hε.le).trans h).trans (up s ξ hξ)
    rw [mul_left_comm] at h0
    have h1 := le_of_mul_le_mul_left h0 (pos ξ)
    have h2 : Real.exp (-(e * r * X.size ξ)) =
        Real.exp (X.size ξ * (t - e * r)) * Real.exp (-(t * X.size ξ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : ε * c * Real.exp (X.size ξ * (t - e * r)) ≤ D := by
      refine le_of_mul_le_mul_right ?_ (Real.exp_pos (-(t * X.size ξ)))
      rw [h2] at h1
      linarith
    have h4 := Real.add_one_le_exp (X.size ξ * (t - e * r))
    rw [le_div_iff₀ (sub_pos.2 he), le_div_iff₀ (mul_pos hε hc)]
    nlinarith [mul_pos hε hc]

end w277889

namespace w277889

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype S] {k m : ℕ}
  (X : w056197 σ α β δ S k m) {χ : γ → α} {e n : ℕ}

private theorem w457105 (d : σ →₀ ℕ) (ξ : σ → ℂ) : w759223 d ξ ≠ 0 :=
  Complex.exp_ne_zero _

private theorem w433686 : Real.exp Real.pi ≤ 48 := by
  refine le_of_sq_le_sq ?_ (by norm_num)
  calc _ = Real.exp (2 * Real.pi) := by rw [← Real.exp_nat_mul, Nat.cast_ofNat]
    _ ≤ Real.exp 1 ^ 7 := by
      rw [Real.exp_one_pow]
      exact Real.exp_le_exp.2 (by push_cast; linarith [Real.pi_lt_d2])
    _ ≤ 3 ^ 7 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    _ ≤ _ := by norm_num

private theorem w362598 (A k m e : ℕ) :
    (A + 1) * (2 * ((k + m + 1) * e + 5)) ≤ w421983 A k m e := by
  rw [w421983, mul_pow, mul_comm]
  refine Nat.mul_le_mul ?_ (Nat.le_self_pow (by omega) _)
  generalize hN : (k + m + 1) * e + 5 = N
  calc 2 * N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul (Nat.le_self_pow (by omega) _) Nat.lt_two_pow_self.le
    _ ≤ _ := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (le_trans (by norm_num) (Nat.le_self_pow A.succ_ne_zero 48)) _

private theorem w040680 (d : σ →₀ ℕ) (ξ : σ → ℂ) {B : ℕ} (hB : 0 < B) {t : ℂ}
    (ht : t.im = -1 / B) :
    ‖w759223 d fun j => ξ j + t‖ ≤ ‖w759223 d ξ‖ * Real.exp Real.pi ^ d.degree := by
  have b : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [w760923, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  have : (Real.pi * Complex.I * t).re = Real.pi / B := by simp [ht]; ring
  rw [this]
  exact div_le_self Real.pi_pos.le b

private theorem w056197.w206149 {A : ℕ} (hA : X.v686540 A)
    (hn : Fintype.card γ + n = k * e) (s : S)
    (o) : w787938 X.domain (w421983 A k m e) fun ξ => X.w993968 χ e n s ξ o := by
  obtain ⟨t, a, b⟩ := o
  have h₁ := hA.base s a
  have h₂ := hA.fibre s b
  have hσ := hA.card.1
  have bound : ∀ i, (i + 1) * (A + Fintype.card σ) ≤ (i + 1) * (2 * A) :=
    fun i => Nat.mul_le_mul_left _ (by omega)
  refine w787938.mono ?_ (w362598 A k m e)
  rcases t with (_ | _) | j
  · refine (((h₁.mul h₂).mul ((h₁.pow (k * e)).mul (h₂.pow (m * e)))).congr fun ξ _ => by
      simp only [w056197.w993968, Sum.elim_inl, Bool.cond_false]; ring).mono ?_
    nlinarith [bound (k * e + m * e + 2), Nat.zero_le (A * e), Nat.zero_le ((k + m + 1) * e)]
  · have h₃ := w787938.v227210 (s := Finset.univ) fun c _ => hA.base s (χ c)
    refine (((h₁.mul h₂).mul ((h₃.mul (h₁.pow n)).mul (h₂.pow (m * e)))).congr fun ξ _ => by
      simp only [w056197.w993968, Sum.elim_inl, Bool.cond_true]; ring).mono ?_
    rw [Finset.card_univ, ← add_mul, hn]
    nlinarith [bound (k * e + m * e + 3), Nat.zero_le (A * e), Nat.zero_le ((k + m + 1) * e)]
  · refine (((h₁.mul h₂).mul ((hA.form s j).pow e)).congr fun ξ _ => by
      simp only [w056197.w993968, Sum.elim_inr]; ring).mono ?_
    nlinarith [bound (e + 1), Nat.zero_le (A * (k * e)), Nat.zero_le (A * (m * e)),
      Nat.zero_le ((k + m + 1) * e)]

omit [Fintype α] [Fintype β] [Fintype δ] [Fintype S] in
private theorem w056197.w960989 (hn : Fintype.card γ + n = k * e) {s s' : S}
    {ξ w005195 : σ → ℂ}
    (h : ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ X.base s ξ = c • X.base s' w005195 ∧
      X.fibre s ξ = d • X.fibre s' w005195 ∧
      X.form s ξ = (c ^ k * d ^ m) • X.form s' w005195) :
    ∃ c : ℂ, c ≠ 0 ∧ X.w993968 χ e n s ξ = c • X.w993968 χ e n s' w005195 := by
  obtain ⟨c, d, hc, hd, h₁, h₂, h₃⟩ := h
  have n₁ := w457105 X.denominator ξ
  have n₂ := w457105 X.denominator w005195
  refine ⟨(w759223 X.denominator ξ / w759223 X.denominator w005195) ^ (m * e + 1) *
    (c * c ^ (k * e)) * (d * d ^ (m * e)), by positivity, funext fun ⟨t, a, b⟩ => ?_⟩
  have hk : c ^ (k * e) = c ^ Fintype.card γ * c ^ n := by rw [← hn, pow_add]
  rcases t with (_ | _) | j <;>
    simp only [w056197.w993968, h₁, h₂, h₃, Sum.elim_inl, Sum.elim_inr, Bool.cond_true,
      Bool.cond_false, Pi.smul_apply,
      smul_eq_mul, mul_pow, div_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← pow_mul]
  · field_simp
  · rw [hk]
    field_simp
  · field_simp

omit [Fintype S] in
private theorem w056197.w298045 (hn : Fintype.card γ + n = k * e) (s : S) {ξ : σ →
    ℂ} {C : ℝ}
    (hC : 1 ≤ C) (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (h₃ : ∀ j,
      ‖X.form s ξ j‖ ≤ C) :
    ‖X.w993968 χ e n s ξ‖ ≤ ‖w759223 X.denominator ξ‖ ^ (m * e + 1) *
      (C * C * C ^ (k * e + m * e + e)) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ⟨t, a, b⟩ => ?_
  rw [w056197.w993968, norm_mul, norm_pow, norm_mul, norm_mul]
  gcongr
  · exact h₁ a
  · exact h₂ b
  rcases t with (_ | _) | j
  · rw [Sum.elim_inl, Bool.cond_false, norm_mul, norm_pow, norm_pow]
    calc _ ≤ C ^ (k * e) * C ^ (m * e) := by gcongr <;> simp [h₁, h₂]
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hC (by omega)
  · rw [Sum.elim_inl, Bool.cond_true, norm_mul, norm_mul, norm_pow, norm_pow, norm_prod]
    calc _ ≤ (∏ _c : γ, C) * C ^ n * C ^ (m * e) := by gcongr <;> simp [h₁, h₂]
      _ ≤ _ := by
        rw [Finset.prod_const, Finset.card_univ, ← pow_add, ← pow_add]
        exact pow_le_pow_right₀ hC (by omega)
  · rw [Sum.elim_inr, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (h₃ j) e).trans (pow_le_pow_right₀ hC (by omega))

omit [Fintype S] in
private theorem w056197.w890794 (χ : γ → α) (e n : ℕ) (s : S) {ξ : σ →
    ℂ} (hξ : ξ ∈ X.reduced) :
    ‖w759223 X.denominator ξ‖ ^ (m * e + 1) ≤ 2 ^ (2 + k * e + m * e) * ‖X.w993968 χ e n s
      ξ‖ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (.inl false, a, b)) (by
    positivity))
  simp only [w056197.w993968, Sum.elim_inl, Bool.cond_false, norm_mul, norm_pow]
  calc _ = 2 ^ (2 + k * e + m * e) * (‖w759223 X.denominator ξ‖ ^ (m * e + 1) *
        (1 / 2 * (1 / 2) * ((1 / 2) ^ (k * e) * (1 / 2) ^ (m * e)))) := by
        rw [← pow_two, ← mul_assoc (_ ^ 2), ← pow_add, ← pow_add, mul_left_comm, ← mul_pow]
        simp
    _ ≤ _ := by gcongr

theorem w056197.w195284 {A : ℕ} (hA : X.v686540 A) (hn : Fintype.card γ + n = k * e) :
    ∃ Y : System σ _ S (w421983 A k m e),
      Y.domain = X.domain ∧ Y.reduced = X.reduced ∧ Y.value = X.w993968 χ e n := by
  have w865349 : A + 1 ≤ w421983 A k m e :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (w362598 A k m e)
  have hσ := hA.card.1
  have hS := hA.card.2.2.2.2
  refine ⟨
    { domain := X.domain
      reduced := X.reduced
      value := X.w993968 χ e n
      pos := by omega
      w455934 := by omega
      w323271 := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      w633720 := X.w633720
      w270036 := X.w270036
      w148789 := X.w206149 hA hn
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h =>
        ⟨h.1, X.w960989 hn h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h =>
        ⟨h.1, X.w960989 hn h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  obtain ⟨mem, hC⟩ := hA.upper ξ hξ _ (by omega) t ht
  refine ⟨mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s
  have one : (1 : ℝ) ≤ A + 1 := le_add_of_nonneg_left A.cast_nonneg
  have succ : (A : ℝ) ≤ A + 1 := (lt_add_one _).le
  have l₁ := X.w298045 (χ := χ) hn s one (fun a => (h₁ a).trans succ) (fun b =>
    (h₂ b).trans succ)
    fun j => (h₃ j).trans succ
  have l₂ : ‖w759223 X.denominator fun j => ξ j + t‖ ≤ ‖w759223 X.denominator ξ‖ * 48 ^ A :=
    (w040680 X.denominator ξ (by omega) ht).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (Real.exp_pos _).le w433686 _).trans (pow_le_pow_right₀ (by
        norm_num) hA.degree))
      (norm_nonneg _))
  have l₃ := X.w890794 χ e n s hξ
  have split : (k + m + 1) * e = k * e + m * e + e := by ring
  calc _ ≤ (‖w759223 X.denominator ξ‖ * 48 ^ A) ^ (m * e + 1) *
        ((A + 1) * (A + 1) * (A + 1) ^ (k * e + m * e + e)) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (2 + k * e + m * e) * ‖X.w993968 χ e n s ξ‖ * (48 ^ A) ^ (m * e + 1) *
        (A + 1) ^ (2 + (k * e + m * e + e)) := by
      rw [mul_pow, ← pow_two, ← pow_add]
      gcongr
    _ ≤ 48 ^ ((k + m + 1) * e + 5) * ‖X.w993968 χ e n s ξ‖ * (48 ^ A) ^ ((k + m + 1) * e + 5) *
        (A + 1) ^ ((k + m + 1) * e + 5) := by
      gcongr ?_ * _ * ?_ * ?_
      · exact (pow_le_pow_left₀ zero_le_two (by norm_num) _).trans (pow_le_pow_right₀ (by
          norm_num) (by omega))
      · exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega)
      · exact pow_le_pow_right₀ one (by omega)
    _ = _ := by
      simp only [w421983, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat, pow_succ 48 A,
        mul_pow]
      ring

end w277889

namespace w277889

open Height Module

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [Fintype S] {k m : ℕ}
  (X : w056197 σ α β δ S k m) {χ : γ → α} {e n : ℕ} {r t : ℝ}

theorem w056197.w019347 {A : ℕ} (hA : X.v686540 A) (hχ : X.w155511 χ t) (hl : X.w885911 r)
    (he : e * r < t)
    (hn : Fintype.card γ + n = k * e) :
      ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : α → L)
      (x : β → L) (w : δ → L) s, ∀ ξ ∈ X.domain, ∀ a b c : ℂ, X.base s ξ = a • (i ∘ y) →
        X.fibre s ξ = b • (i ∘ x) →
        X.form s ξ = c • (i ∘ w) → (∀ c, X.base s ξ (χ c) ≠ 0) →
          n * logHeight y + m * e * logHeight x ≤
            e * logHeight w + w023460 (w421983 A k m e) * finrank ℚ L := by
  obtain ⟨Y, hd, hr, w573381⟩ := X.w195284 hA hn
  intro L _ _ i y x w s ξ hξ a b c ha hb hc h₀
  have hB : (A + 1) * ((A + 1) * (A + 1)) ≤ w421983 A k m e :=
    calc (A + 1) * ((A + 1) * (A + 1)) = (A + 1) ^ 3 := by ring
      _ ≤ (48 ^ (A + 1) * (A + 1)) ^ 3 :=
        Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by positivity)) 3
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by omega)
  obtain ⟨-, cα, cβ, w439957, -⟩ := hA.card
  have c₂ : Fintype.card (α × β) ≤ (A + 1) * (A + 1) := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (by omega)
  have c₃ : Fintype.card (δ × α × β) ≤ (A + 1) * ((A + 1) * (A + 1)) := by
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) c₂
  obtain ⟨y₀, x₀⟩ : X.base s ξ ≠ 0 ∧ X.fibre s ξ ≠ 0 := by
    obtain ⟨s', w005195, w474137, c', d', c₀, d₀, e₁, e₂, -⟩ := X.reduce s ξ hξ
    obtain ⟨⟨a', h₁⟩, b', h₂⟩ := X.lower s' w005195 w474137
    rw [e₁, e₂]
    refine ⟨smul_ne_zero c₀ fun z => ?_, smul_ne_zero d₀ fun z => ?_⟩
    · norm_num [z] at h₁
    · norm_num [z] at h₂
  rw [ha] at y₀
  rw [hb] at x₀
  have hy : y ≠ 0 := fun z => right_ne_zero_of_smul y₀ (by ext; simp [z])
  have hx : x ≠ 0 := fun z => right_ne_zero_of_smul x₀ (by ext; simp [z])
  have key := w070694 σ _ S _ _ _ Y (Prod.map .inr id) (fun u =>
    (.inl true, u)) (c₃.trans hB)
    ((c₂.trans (Nat.le_mul_of_pos_left _ A.succ_pos)).trans hB)
    (X.w786502 hl hr w573381) (X.w919549 hχ hl he hd hr w573381) L i
    (fun u => (y ^ (n + 1)) u.1 * (x ^ (m * e + 1)) u.2) (fun o =>
      (w ^ e) o.1 * (y o.2.1 * x o.2.2)) (Y.value s ξ)
    ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩
    (w759223 X.denominator ξ ^ (m * e + 1) * (∏ c,
      X.base s ξ (χ c)) * a ^ (n + 1) * b ^ (m * e + 1))
    (w759223 X.denominator ξ ^ (m * e + 1) * a * b * c ^ e)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _))
      (Finset.prod_ne_zero_iff.2 fun c _ => h₀ c)) (pow_ne_zero _ (left_ne_zero_of_smul y₀)))
      (pow_ne_zero _ (left_ne_zero_of_smul x₀)))
    (by
      funext u
      simp only [w573381, w056197.w993968, Function.comp_apply, Sum.elim_inl, Bool.cond_true,
        Pi.smul_apply,
        smul_eq_mul]
      generalize ∏ c, X.base s ξ (χ c) = P
      simp only [ha, hb, Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, map_mul,
        map_pow]
      ring)
    (by
      funext u
      simp only [w573381, w056197.w993968, ha, hb, hc, Function.comp_apply, Prod.map_fst,
        Prod.map_snd, id,
        Sum.elim_inr, Pi.smul_apply, smul_eq_mul, Pi.pow_apply, map_mul, map_pow]
      ring)
  have up : logHeight (fun o : δ × α × β => (w ^ e) o.1 * (y o.2.1 * x o.2.2)) ≤
      e * logHeight w + (logHeight y + logHeight x) := by
    rcases eq_or_ne (w ^ e) 0 with z | z
    · rw [z, show (fun o : δ × α × β =>
        (0 : δ → L) o.1 * (y o.2.1 * x o.2.2)) = 0 from funext fun _ => zero_mul _,
        logHeight_zero]
      positivity
    · have yx : (fun u : α × β => y u.1 * x u.2) ≠ 0 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.1 hy
        obtain ⟨b, hb⟩ := Function.ne_iff.1 hx
        exact Function.ne_iff.2 ⟨(a, b), mul_ne_zero ha hb⟩
      rw [← logHeight_pow, ← logHeight_fun_mul_eq hy hx, ← logHeight_fun_mul_eq z yx]
  have pow : ∀ {ι : Type} {z : ι → L} (l : ℕ), z ≠ 0 → z ^ l ≠ 0 := fun l h => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    exact Function.ne_iff.2 ⟨a, pow_ne_zero l ha⟩
  rw [logHeight_fun_mul_eq (pow _ hy) (pow _ hx), logHeight_pow, logHeight_pow] at key
  push_cast at key
  linarith

end w277889
