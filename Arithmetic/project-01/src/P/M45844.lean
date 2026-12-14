import P.M41203
import P.M25243

namespace w277889

section
variable {α β : Type} {k n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ}

theorem w746258.pow (h : w746258 k n F) (e : ℕ) : w746258 k (n * e) fun x z => F x z ^ e := by
  induction e with
  | zero => simpa using w746258.one
  | succ e ih => simpa only [pow_succ, Nat.mul_succ] using ih.mul h

theorem w746258.w596744 (a : α) (e : ℕ) : w746258 k e fun x (_ : β → ℂ) => x a ^ e := by
  simpa only [one_mul] using (w746258.left (k := k) (β := β) a).pow e

theorem w746258.v227210 {γ : Type} [Fintype γ] (χ : γ → α) :
    w746258 k (Fintype.card γ) fun x (_ : β → ℂ) => ∏ c, x (χ c) := by
  classical
  have key (s : Finset γ) : w746258 k s.card fun x (_ : β → ℂ) => ∏ c ∈ s, x (χ c) := by
    induction s using Finset.induction_on with
    | empty => simpa using w746258.one
    | insert c s hc ih =>
      simpa only [Finset.prod_insert hc, Finset.card_insert_of_notMem hc, add_comm] using (w746258.left (χ c)).mul ih
  exact key Finset.univ

theorem w746258.smul (h : w746258 k n F) (c : ℂ) (x : α → ℂ) (z : β → ℂ) :
    F (c • x) (c ^ k • z) = c ^ n * F x z := by
  induction h with
  | one => simp
  | left a => simp
  | right b => simp
  | mul _ _ hF hG =>
    simp only [hF, hG]
    ring

theorem w746258.v901280 (h : w746258 k n F) (C : ℝ) :
    ∃ D : ℝ, ∀ x z, (∀ a, ‖x a‖ ≤ C) → (∀ b, ‖z b‖ ≤ C) → ‖F x z‖ ≤ D := by
  induction h with
  | one => exact ⟨1, fun _ _ _ _ => norm_one.le⟩
  | left a => exact ⟨C, fun _ _ hx _ => hx a⟩
  | right b => exact ⟨C, fun _ _ _ hz => hz b⟩
  | mul _ _ hF hG =>
    obtain ⟨D, hD⟩ := hF
    obtain ⟨E, hE⟩ := hG
    exact ⟨D * E, fun x z hx hz => norm_mul_le_of_le (hD x z hx hz) (hE x z hx hz)⟩

end

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype S] {k : ℕ} (X : w127848 σ α β S k)

omit [Fintype S] in
theorem w127848.w148789 {n : ℕ} {F : (α → ℂ) → (β → ℂ) → ℂ} (h : w746258 k n F) (s : S) :
    ∃ B, w787938 X.domain B fun ξ => F (X.null s ξ) (X.form s ξ) := by
  induction h with
  | one => exact ⟨0, w787938.const IsOfFinOrder.one⟩
  | left a => exact X.w839617 s a
  | right b => exact X.w400264 s b
  | mul _ _ hF hG =>
    obtain ⟨A, hA⟩ := hF
    obtain ⟨B, hB⟩ := hG
    exact ⟨_, hA.mul hB⟩

theorem w127848.w195284 {ι : Type} [Fintype ι] {n : ℕ} {F : ι → (α → ℂ) → (β → ℂ) → ℂ}
    (hF : ∀ i, w746258 k n (F i)) (pure : ∀ a, ∃ i, ∀ x z, F i x z = x a ^ n) (A : ℕ) :
    ∃ B, A ≤ B ∧ ∃ Y : System σ ι S B, Y.domain = X.domain ∧ Y.reduced = X.reduced ∧
      ∀ s ξ i, Y.value s ξ i = F i (X.null s ξ) (X.form s ξ) := by
  obtain ⟨R, C, U, sub, dom, shift, bound⟩ := X.upper
  choose E hE using fun p : S × ι => X.w148789 (hF p.2) p.1
  choose D hD using fun i => (hF i).v901280 C
  obtain ⟨E₀, w636585⟩ := Finite.exists_le E
  obtain ⟨D₀, w341762⟩ := Finite.exists_le D
  obtain ⟨N, hN⟩ := exists_nat_ge (2 ^ n * D₀)
  have scale {s s' : S} {ξ w005195 : σ → ℂ} {c : ℂ} (h : X.null s ξ = c • X.null s' w005195)
      (h' : X.form s ξ = c ^ k • X.form s' w005195) :
      (fun i => F i (X.null s ξ) (X.form s ξ)) = c ^ n • fun i => F i (X.null s' w005195) (X.form s' w005195) :=
    funext fun i => by rw [h, h', (hF i).smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨B, hB⟩ : ∃ B, B = A + R + N + E₀ + Fintype.card σ + Fintype.card S + 1 := ⟨_, rfl⟩
  refine ⟨B, by omega,
    { domain := X.domain
      reduced := X.reduced
      value := fun s ξ i => F i (X.null s ξ) (X.form s ξ)
      pos := by omega
      w455934 := by omega
      w323271 := by omega
      isOpen := X.isOpen
      isPreconnected := X.isPreconnected
      w633720 := X.w633720
      w270036 := X.w270036
      w148789 := fun s i => (hE (s, i)).mono ((w636585 _).trans (by omega))
      conjugate := fun s s' ξ hξ => ?_
      reduce := fun s ξ hξ => ?_
      lower := fun ξ hξ t ht => ?_ }, rfl, rfl, fun _ _ _ => rfl⟩
  · obtain ⟨w005195, w474137, c, c₀, h, h'⟩ := X.conjugate s s' ξ hξ
    exact ⟨w005195, w474137, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  · obtain ⟨s', w005195, w474137, c, c₀, h, h'⟩ := X.reduce s ξ hξ
    exact ⟨s', w005195, w474137, c ^ n, pow_ne_zero n c₀, scale h h'⟩
  have mem := shift ξ hξ B (by omega) t ht
  refine ⟨dom mem, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
  obtain ⟨a, ha⟩ := X.lower s ξ hξ
  obtain ⟨j, hj⟩ := pure a
  have low : (1 / 2 : ℝ) ^ n ≤ ‖fun i => F i (X.null s ξ) (X.form s ξ)‖ := by
    refine le_trans ?_ (norm_le_pi_norm _ j)
    rw [hj, norm_pow]
    gcongr
  have size : (N : ℝ) ≤ B := Nat.cast_le.2 (by omega)
  calc _ ≤ D₀ := (hD i _ _ (bound s _ mem).1 (bound s _ mem).2).trans (w341762 i)
    _ = 2 ^ n * D₀ * (1 / 2) ^ n := by rw [mul_right_comm, ← mul_pow]; simp
    _ ≤ B * (1 / 2) ^ n := by gcongr; exact hN.trans size
    _ ≤ _ := by gcongr

end w277889
