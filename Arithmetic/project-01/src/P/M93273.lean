import P.M86570
import P.M60607

namespace w595962.v240081

open w242173.K w123946 Matrix NumberField Height Module w544855

namespace w379968

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ}

theorem w549830 {r : ℕ} {F : V (Fin g) → ℂ} (h : w463289 X.Ω X.lattice (r ^ 2) F) (ν : ℕ) :
    w463289 X.Ω X.lattice ((r * ν) ^ 2) fun x => F ((ν : ℝ) • x) := by
  have e : (((r * ν) ^ 2 : ℕ) : ℝ) = (ν : ℝ) ^ 2 * ((r ^ 2 : ℕ) : ℝ) := by push_cast; ring
  exact ⟨e ▸ w040034 h.1 _, fun l hl => by rw [e, w717194, ← w882731, h.2 _ (nsmul_mem hl ν)]⟩

theorem w563779 {σ : Γ} {a : V (Fin g)} (h : X.w581457 σ a a) {ν : ℕ} (w366876 : ν ≠ 0) :
    X.w581457 σ (ν • a) (ν • a) := by
  intro r r₀ hr
  obtain ⟨κ, w568087, e⟩ := h (r * ν) (mul_ne_zero r₀ w366876) (hr.mul_right ν)
  refine ⟨κ, w568087, fun F F' hF hF' c => ?_⟩
  have c' : w276763 σ.1 (X.action σ) (fun x => F ((ν : ℝ) • x)) fun x => F' ((ν : ℝ) • x) := by
    simpa only [Nat.cast_one, div_one] using c.v563462 ν one_ne_zero
  have := e _ _ (w549830 hF ν) (w549830 hF' ν) c'
  simpa only [Nat.cast_smul_eq_nsmul] using this

theorem w909694 {a : V (Fin g)} (h : X.w847327 a) {ν : ℕ} (w366876 : ν ≠ 0) : X.w847327 (ν • a) :=
  fun σ => w563779 (h σ) w366876

theorem w164688 (hU : w436331) {a a' : V (Fin g)} (h : X.w847327 a) {ν : ℕ} (w366876 : ν ≠ 0)
    (hp : ν • a - a' ∈ X.v610481) : X.w847327 a' := fun σ => by
  have m : a' - ν • a ∈ X.v610481 := by rw [← neg_sub]; exact neg_mem hp
  exact ((hU g k Γ X σ).1 _ _ a' a' (w563779 (h σ) w366876) m).2 m

theorem w057775 {r : ℕ} {ι L : Type} [Field L] {G : ι → V (Fin g) → ℂ}
    (hG : ∀ l, w463289 X.Ω X.lattice (r ^ 2) (G l)) {x p : V (Fin g)} (hp : p ∈ X.v610481)
    {i : L →+* ℂ} {y : ι → L} (h : v760179 i y (G · x)) : v760179 i y (G · (x + p)) := by
  obtain ⟨l, hl, rfl⟩ := w544855.w030019.1 hp
  obtain ⟨κ, w568087, e⟩ := h
  obtain ⟨c, c₀, hc⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ m, G m x = c * G m (x + v382633 l) := by
    refine ⟨ex (((r ^ 2 : ℕ) : ℝ) * sym (v382633 l) x), w561525.w714227 _, fun m => ?_⟩
    have t := congrFun ((hG m).2 l hl) x
    rw [v159054] at t
    exact t.symm
  refine ⟨c⁻¹ * κ, mul_ne_zero (inv_ne_zero c₀) w568087, funext fun m => ?_⟩
  have e' := congrFun e m
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at e' ⊢
  rw [hc m] at e'
  rw [mul_assoc, ← e', ← mul_assoc, inv_mul_cancel₀ c₀, one_mul]

theorem w588032 (c : ℝ) {K : ℝ} (K₀ : 0 < K) : ∀ᶠ j : ℕ in Filter.atTop, c ≤ K * (j : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c / K)
  filter_upwards [Filter.eventually_ge_atTop (N + 1)] with j hj
  have h1 : (N : ℝ) + 1 ≤ j := by exact_mod_cast hj
  have h2 : c ≤ K * N := by rw [div_le_iff₀ K₀] at hN; linarith
  have h3 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
  calc c ≤ K * N := h2
    _ ≤ K * j := by gcongr; linarith
    _ ≤ K * j ^ 2 := by gcongr

theorem w326939 (hC : v687229) {a : V (Fin g)} {η : ℝ} (ha : X.w847327 a) {r : ℕ} {ι : Type} [Fintype ι]
    {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.w731894 r F) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : w502703 F a (r ^ 2 * η)) : 0 ≤ η := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r r ι ι F F hΓ hF hF hz
  by_contra! hη
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have ε₀ : 0 < -(r ^ 2 * η) / 2 := by nlinarith
  obtain ⟨j, hj, j₁⟩ := ((hg _ ε₀).and (Filter.eventually_ge_atTop 1)).exists
  obtain ⟨x, -, hx, -, -⟩ := hc (j • a) (w909694 ha (by omega))
  have b := hj L i x hx
  have j₀ : (1 : ℝ) ≤ j := by exact_mod_cast j₁
  have n : (r ^ 2 * η + -(r ^ 2 * η) / 2) * (j : ℝ) ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have := mul_neg_of_pos_of_neg d₀ n
  linarith [logHeight_nonneg x]

theorem w742532 (hH : w221754) (hC : v687229) {a : V (Fin g)} {η : ℝ} (ha : X.w847327 a)
    {r s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {F : ι → V (Fin g) → ℂ} {G : κ → V (Fin g) → ℂ}
    (hΓ : Γ.index ≠ 0) (hF : X.w731894 r F) (hG : X.w731894 s G) (hz : ∀ x, ∃ l, F l x ≠ 0)
    (hg : w502703 F a (r ^ 2 * η)) : w502703 G a (s ^ 2 * η) := by
  obtain ⟨L, _, _, i, c, hc⟩ := hC g k Γ X r s ι κ F G hΓ hF hG hz
  intro ε ε₀
  have r₀ : (0 : ℝ) < r ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hF.ne_zero)) 2
  have s₀ : (0 : ℝ) < s ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hG.ne_zero)) 2
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have δ₀ : 0 < r ^ 2 * ε / (2 * s ^ 2) := by positivity
  have K₀ : 0 < r ^ 2 * finrank ℚ L * (ε / 2) := by positivity
  filter_upwards [hg _ δ₀, w588032 c K₀, Filter.eventually_ge_atTop 1] with j hj hb j₁ L' _ _ i' y' hy'
  obtain ⟨x, y, hx, hy, hxy⟩ := hc (j • a) (w909694 ha (by omega))
  have e := hH κ L L' i i' (G · (j • a)) y y' hy hy'
  have w279451 := hj L i x hx
  have w964495 : r ^ 2 * logHeight y ≤ r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) :=
    calc r ^ 2 * logHeight y ≤ s ^ 2 * logHeight x + c := hxy
      _ ≤ s ^ 2 * (finrank ℚ L * ((r ^ 2 * η + r ^ 2 * ε / (2 * s ^ 2)) * j ^ 2)) +
          r ^ 2 * finrank ℚ L * (ε / 2) * j ^ 2 := by gcongr
      _ = r ^ 2 * (finrank ℚ L * ((s ^ 2 * η + ε) * j ^ 2)) := by
        have s₁ : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hG.ne_zero
        field_simp
        ring
  have w128753 := le_of_mul_le_mul_left w964495 r₀
  have w301157 : (0 : ℝ) < finrank ℚ L' := Nat.cast_pos.2 finrank_pos
  have : logHeight y' / finrank ℚ L' ≤ (s ^ 2 * η + ε) * j ^ 2 := by
    rw [← e, div_le_iff₀ d₀]
    linarith
  rw [div_le_iff₀ w301157] at this
  linarith

theorem w184711 (hH : w221754) (hC : v687229) {a : V (Fin g)} {η : ℝ} (ha : X.w847327 a) {r : ℕ}
    {ι : Type} [Fintype ι] {F : ι → V (Fin g) → ℂ} (hΓ : Γ.index ≠ 0) (hF : X.w731894 r F)
    (hz : ∀ x, ∃ l, F l x ≠ 0) (hg : w502703 F a (r ^ 2 * η)) : X.w914227 a η :=
  ⟨w326939 hC ha hΓ hF hz hg, fun _ _ _ _ hG => w742532 hH hC ha hΓ hF hG hz hg⟩

theorem w369362 {a a' : V (Fin g)} {η : ℝ} {ν : ℕ} (w366876 : ν ≠ 0) (hp : ν • a - a' ∈ X.v610481)
    (h : X.w914227 a η) : X.w914227 a' (ν ^ 2 * η) := by
  have v₀ : (0 : ℝ) < ν ^ 2 := pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero w366876)) 2
  refine ⟨mul_nonneg v₀.le h.1, fun r ι _ G hG ε ε₀ => ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h.2 r ι G hG (ε / ν ^ 2) (div_pos ε₀ v₀))
  refine Filter.eventually_atTop.2 ⟨N, fun j hj L _ _ i y hy => ?_⟩
  have w430668 : N ≤ j * ν := le_trans hj (Nat.le_mul_of_pos_right j (Nat.pos_of_ne_zero w366876))
  have e : j • a' + j • (ν • a - a') = (j * ν) • a := by rw [← smul_add, add_sub_cancel, mul_smul]
  have := hN _ w430668 L i y (e ▸ w057775 hG.form (nsmul_mem hp j) hy)
  calc logHeight y ≤ finrank ℚ L * ((r ^ 2 * η + ε / ν ^ 2) * ((j * ν : ℕ) : ℝ) ^ 2) := this
    _ = finrank ℚ L * ((r ^ 2 * (ν ^ 2 * η) + ε) * j ^ 2) := by push_cast; field_simp

end w379968

open w379968 in
theorem w055101 : w436331 → w221754 → v687229 → w379968 := by
  intro hU hH hC g k Γ X a η ha
  exact ⟨fun _ _ _ _ hΓ hF hz hg => w184711 hH hC ha hΓ hF hz hg,
    fun _ _ w366876 hp => ⟨w164688 hU ha w366876 hp, w369362 w366876 hp⟩⟩

end w595962.v240081
