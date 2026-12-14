import P.M23978
import P.M25243

namespace w277889

variable {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype γ] [Fintype S] {k m : ℕ}
  (X : w650972 σ α β γ S k m)

private theorem w457105 (d : σ →₀ ℕ) (ξ : σ → ℂ) : w759223 d ξ ≠ 0 := Complex.exp_ne_zero _

private theorem w542967 {ι : Type} [Fintype ι] {H : Set (σ → ℂ)} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i, ∃ B, w787938 H B (F i)) : ∃ B, w787938 H B fun ξ => ∏ i, F i ξ := by
  choose B hB using h
  obtain ⟨A, hA⟩ := Finite.exists_le B
  exact ⟨_, w787938.v227210 fun i _ => (hB i).mono (hA i)⟩

private theorem w040680 (d : σ →₀ ℕ) (ξ : σ → ℂ) {B : ℕ} (hB : 0 < B) {t : ℂ} (ht : t.im = -1 / B) :
    ‖w759223 d fun j => ξ j + t‖ ≤ ‖w759223 d ξ‖ * Real.exp Real.pi ^ d.degree := by
  have b : (1 : ℝ) ≤ B := by exact_mod_cast hB
  rw [w760923, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  have : (Real.pi * Complex.I * t).re = Real.pi / B := by simp [ht]; ring
  rw [this]
  exact div_le_self Real.pi_pos.le b

private theorem w787938.v357307 {H : Set (σ → ℂ)} {B : ℕ} {F : (σ → ℂ) → ℂ} (h : w787938 H B F)
    (hH : IsOpen H) {ξ : σ → ℂ} (hξ : ξ ∈ H) (v : σ → ℂ) : DifferentiableAt ℂ (fun t : ℂ => F (ξ + t • v)) 0 := by
  obtain ⟨a, ha, -⟩ := h
  exact DifferentiableAt.comp (g := F) 0 (by simpa using (ha.v950055 hH ξ hξ).differentiableAt) (by fun_prop)

private theorem w167911 {G f : ℂ → ℂ} {c : ℂ} (hG : DifferentiableAt ℂ G 0) (w400965 : G 0 ≠ 0)
    (hf : DifferentiableAt ℂ f 0) (h : HasDerivAt (fun t => G t * f t) (c * (G 0 * f 0)) 0) :
    HasDerivAt f ((c - deriv G 0 / G 0) * f 0) 0 := by
  have e := (hG.hasDerivAt.fun_mul hf.hasDerivAt).unique h
  convert hf.hasDerivAt using 1
  field_simp
  linear_combination -e

omit [Fintype γ] [Fintype S] in
private theorem w650972.w206149 (e : ℕ) (s : S) (o) :
    ∃ B, w787938 X.domain B fun ξ => X.w993968 (k * e) (m * e) e s ξ o := by
  cases o with
  | none =>
    obtain ⟨B, h⟩ := X.w400264 s
    exact ⟨_, (h.pow e).congr fun ξ _ => by simp [w650972.w993968, mul_pow, pow_mul]⟩
  | some u =>
    obtain ⟨A, h₁⟩ := w542967 fun i => X.w102492 s (u.1 i)
    obtain ⟨B, h₂⟩ := w542967 fun i => X.w158924 s (u.2 i)
    exact ⟨_, (h₁.mul h₂).congr fun ξ _ => by simp [w650972.w993968, Finset.prod_mul_distrib, mul_left_comm]⟩

omit [Fintype γ] [Fintype S] in
private theorem w650972.w960989 (e : ℕ) {s s' : S} {ξ w005195 : σ → ℂ} (h : ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
    X.base s ξ = c • X.base s' w005195 ∧ X.fibre s ξ = d • X.fibre s' w005195 ∧ X.form s ξ = c ^ k * d ^ m * X.form s' w005195) :
    ∃ c : ℂ, c ≠ 0 ∧ X.w993968 (k * e) (m * e) e s ξ = c • X.w993968 (k * e) (m * e) e s' w005195 := by
  obtain ⟨c, d, hc, hd, h₁, h₂, h₃⟩ := h
  have n := w457105 X.denominator ξ
  have n' := w457105 X.denominator w005195
  refine ⟨(w759223 X.denominator ξ / w759223 X.denominator w005195) ^ (m * e) * c ^ (k * e) * d ^ (m * e),
    by positivity, funext fun o => ?_⟩
  cases o <;>
  · simp only [w650972.w993968, h₁, h₂, h₃, Option.elim, Pi.smul_apply, smul_eq_mul, mul_pow, div_pow,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    field_simp

omit [Fintype γ] [Fintype S] in
private theorem w650972.w298045 (K L e : ℕ) (s : S) {ξ : σ → ℂ} {C : ℝ} (hC : 1 ≤ C)
    (h₁ : ∀ a, ‖X.base s ξ a‖ ≤ C) (h₂ : ∀ b, ‖X.fibre s ξ b‖ ≤ C) (h₃ : ‖X.form s ξ‖ ≤ C) :
    ‖X.w993968 K L e s ξ‖ ≤ ‖w759223 X.denominator ξ‖ ^ L * C ^ (K + L + e) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun o => ?_
  rw [w650972.w993968, norm_mul, norm_pow]
  gcongr
  cases o with
  | none =>
    rw [Option.elim, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) h₃ e).trans (pow_le_pow_right₀ hC (by omega))
  | some u =>
    rw [Option.elim, norm_mul, norm_prod, norm_prod]
    calc _ ≤ (∏ _i : Fin K, C) * ∏ _i : Fin L, C := by gcongr <;> simp [h₁, h₂]
      _ = C ^ (K + L) := by simp [pow_add]
      _ ≤ _ := pow_le_pow_right₀ hC (by omega)

omit [Fintype γ] [Fintype S] in
theorem w650972.w890794 (K L e : ℕ) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    ‖w759223 X.denominator ξ‖ ^ L ≤ 2 ^ (K + L) * ‖X.w993968 K L e s ξ ∘ some‖ := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := X.lower s ξ hξ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ (fun _ => a, fun _ => b)) (by positivity))
  simp only [Function.comp, w650972.w993968, Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    norm_mul, norm_pow]
  calc _ = 2 ^ (K + L) * (‖w759223 X.denominator ξ‖ ^ L * ((1 / 2) ^ K * (1 / 2) ^ L)) := by
        rw [← pow_add, mul_left_comm, ← mul_pow]
        simp
    _ ≤ _ := by gcongr

omit [Fintype γ] in
theorem w650972.w195284 (e A : ℕ) : ∃ B, A ≤ B ∧ ∃ Y : System σ _ S B, Y.domain = X.domain ∧
    Y.reduced = X.reduced ∧ Y.value = X.w993968 (k * e) (m * e) e := by
  obtain ⟨R, C, U, -, hU, hR, hC⟩ := X.upper
  choose E hE using fun p : S × _ => X.w206149 e p.1 p.2
  obtain ⟨E₀, w636585⟩ := Finite.exists_le E
  obtain ⟨T, hT⟩ := exists_nat_ge
    ((Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) * 2 ^ (k * e + m * e))
  refine ⟨A + 1 + Fintype.card σ + Fintype.card S + R + E₀ + T, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := X.w993968 (k * e) (m * e) e
      pos := by omega
      w455934 := by omega
      w323271 := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      w633720 := X.w633720
      w270036 := X.w270036
      w148789 := fun s o => (hE (s, o)).mono ((w636585 _).trans (by omega))
      conjugate := fun s s' ξ hξ => (X.conjugate s s' ξ hξ).imp fun _ h => ⟨h.1, X.w960989 e h.2⟩
      reduce := fun s ξ hξ => (X.reduce s ξ hξ).imp fun _ h => h.imp fun _ h => ⟨h.1, X.w960989 e h.2⟩
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, rfl⟩
  have mem := hR ξ hξ _ (by omega) t ht
  refine ⟨hU mem, fun s => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hC s _ mem
  have l₁ := X.w298045 (k * e) (m * e) e s (le_max_right C 1) (fun a => le_max_of_le_left (h₁ a))
    (fun b => le_max_of_le_left (h₂ b)) (le_max_of_le_left h₃)
  have l₂ := w040680 X.denominator ξ (by omega) ht
  have l₃ := X.w890794 (k * e) (m * e) e s hξ
  have l₄ : ‖X.w993968 (k * e) (m * e) e s ξ ∘ some‖ ≤ ‖X.w993968 (k * e) (m * e) e s ξ‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => norm_le_pi_norm _ (some u)
  calc _ ≤ (‖w759223 X.denominator ξ‖ * Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) *
        max C 1 ^ (k * e + m * e + e) := l₁.trans (by gcongr)
    _ ≤ 2 ^ (k * e + m * e) * ‖X.w993968 (k * e) (m * e) e s ξ‖ *
        (Real.exp Real.pi ^ X.denominator.degree) ^ (m * e) * max C 1 ^ (k * e + m * e + e) := by
      rw [mul_pow]
      gcongr
      exact l₃.trans (by gcongr)
    _ = _ * ‖X.w993968 (k * e) (m * e) e s ξ‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hT.trans (Nat.cast_le.2 (by omega))) (norm_nonneg _)

omit [Fintype γ] [Fintype S] in
theorem w650972.w752385 {K L : ℕ} (hK : K ≠ 0) (hL : L ≠ 0) (e : ℕ) (s : S) {ξ v : σ → ℂ}
    (hξ : ξ ∈ X.reduced) {c : ℂ} (h : ∀ u, HasDerivAt (fun t : ℂ => X.w993968 K L e s (ξ + t • v) (some u))
      (c * X.w993968 K L e s ξ (some u)) 0) : v = 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK
  obtain ⟨L, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL
  obtain ⟨⟨a₀, ha⟩, b₀, hb⟩ := X.lower s ξ hξ
  have mem := X.w633720 hξ
  have a0 : X.base s ξ a₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le ha)
  have w277002 : X.fibre s ξ b₀ ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le hb)
  have n := w457105 X.denominator
  have w544493 : DifferentiableAt ℂ (fun t : ℂ => w759223 X.denominator (ξ + t • v)) 0 := by
    unfold w759223
    fun_prop
  have dA (a) : DifferentiableAt ℂ (fun t : ℂ => X.base s (ξ + t • v) a) 0 :=
    (X.w102492 s a).choose_spec.v357307 X.isOpen mem v
  have w187344 (b) : DifferentiableAt ℂ (fun t : ℂ => X.fibre s (ξ + t • v) b) 0 := by
    simpa only [mul_div_cancel_left₀ _ (n _)] using
      ((X.w158924 s b).choose_spec.v357307 X.isOpen mem v).fun_div w544493 (n _)
  have key (i j : ℕ) {f : ℂ → ℂ} (hf : DifferentiableAt ℂ f 0) := w167911 (c := c)
    (((w544493.fun_pow (L + 1)).fun_mul ((dA a₀).fun_pow i)).fun_mul ((w187344 b₀).fun_pow j)) (by simp [n, a0, w277002]) hf
  have hA (a) := key K (L + 1) (dA a) (by
    convert h (Fin.cons a fun _ => a₀, fun _ => b₀) using 2 <;>
    · simp [w650972.w993968, Fin.prod_univ_succ]
      ring)
  have hB (b) := key (K + 1) L (w187344 b) (by
    convert h (fun _ => a₀, Fin.cons b fun _ => b₀) using 2 <;>
    · simp [w650972.w993968, Fin.prod_univ_succ]
      ring)
  simp only [zero_smul, add_zero] at hA hB
  exact X.w232633 s ξ hξ _ _ v hA hB

end w277889
