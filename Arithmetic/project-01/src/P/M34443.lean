import P.M56451
import P.M80089

namespace w277889

open Height Module

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype S] {k : ℕ} (X : w127848 σ α β S k)
  {γ : Type} [Fintype γ] {χ : γ → α} {r t : ℝ}

theorem w624957.v021012 {n : ℕ} {z : ℂ} (h : w624957 n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, h, rfl⟩ := h
  refine mem_algebraicClosure_iff.1 (multiset_sum_mem l fun ζ m => mem_algebraicClosure_iff.2 ?_)
  obtain ⟨m, hm, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (h ζ m)
  exact IsAlgebraic.of_pow hm (e ▸ isAlgebraic_one)

theorem w412944 {κ : Type} [Fintype κ] {Q : MvPolynomial (Option κ) ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (top : Q.coeff (Finsupp.single none n) ≠ 0) (hc : ∀ d, IsAlgebraic ℚ (Q.coeff d))
    {x : Option κ → ℂ} (hx : ∀ l, IsAlgebraic ℚ (x (some l))) (h : MvPolynomial.eval x Q = 0) :
    IsAlgebraic ℚ (x none) := by
  classical
  let R : Polynomial (algebraicClosure ℚ ℂ) := ∑ d ∈ Q.support, Polynomial.monomial (d none)
    (⟨_, mem_algebraicClosure_iff.2 (hc d)⟩ * ∏ l, ⟨_, mem_algebraicClosure_iff.2 (hx l)⟩ ^ d (some l))
  refine IsAlgebraic.restrictScalars ℚ (S := algebraicClosure ℚ ℂ) ⟨R, fun z => top ?_, ?_⟩
  · have := congrArg (Polynomial.coeff · n) z
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at this
    rw [Finset.sum_eq_single_of_mem _ (MvPolynomial.mem_support_iff.2 top)] at this
    · simpa using congrArg Subtype.val this
    refine fun d m o => ite_eq_right fun e => MvPolynomial.mem_support_iff.1 m (hQ.coeff_eq_zero fun e' => o ?_)
    rw [Finsupp.degree_eq_sum, Fintype.sum_option] at e'
    ext l
    cases l <;> simp_all
  · rw [← h, MvPolynomial.eval_eq', map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fintype.prod_option, mul_assoc, mul_comm]

theorem v849597 {L α β : Type} [Field L] [NumberField L] [Fintype α] [Fintype β] (w : β → L) (y : α → L) :
    logHeight (fun p : β × α => w p.1 * y p.2) ≤ logHeight w + logHeight y := by
  rcases eq_or_ne w 0 with rfl | hw
  · simpa [← Pi.zero_def] using logHeight_nonneg y
  rcases eq_or_ne y 0 with rfl | hy
  · simpa [← Pi.zero_def] using logHeight_nonneg w
  exact (logHeight_fun_mul_eq hw hy).le

omit [Fintype S] in
theorem w127848.w283860 (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.domain) : X.null s ξ ≠ 0 := by
  obtain ⟨s', w005195, m, c, c0, e, -⟩ := X.reduce s ξ hξ
  obtain ⟨a, ha⟩ := X.lower s' w005195 m
  rw [e]
  refine smul_ne_zero c0 fun z => ?_
  norm_num [z] at ha

theorem w127848.w263069 (hχ : X.w155511 χ t) (hl : X.w885911 (fun b _ z => z b) r) {e : ℕ}
    (he : e * r < t) (hk : Fintype.card γ ≤ k * e) : ∃ C : ℕ, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
      (y : α → L) (w : β → L) s, ∀ ξ ∈ X.domain, ∀ u v : ℂ, X.null s ξ = u • (i ∘ y) → X.form s ξ = v • (i ∘ w) →
        (∀ c, X.null s ξ (χ c) ≠ 0) →
          ((k : ℝ) * e - Fintype.card γ) * logHeight y ≤ e * logHeight w + C * finrank ℚ L := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨B, Y, c₁, c₂, im, dom, pt⟩ := X.w433935 (G := fun b _ z => z b ^ e) (H := fun a x _ => x a ^ (n + 1))
    (fun b => (w746258.right b).pow e) (fun a => .w596744 a _) (by omega) hχ (r := e * r) (by
      obtain ⟨c, c0, h⟩ := hl
      refine ⟨c ^ e, by positivity, fun s ξ m => (h s ξ m).imp fun b o => ?_⟩
      rw [norm_pow, mul_assoc, ← mul_neg, Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) o e) he
  refine ⟨w023460 B, fun L _ _ i y w s ξ hξ u v hu w573381 w713276 => ?_⟩
  obtain ⟨p, hp, p₁, p₂⟩ := pt s ξ hξ
  have u0 : u ≠ 0 := fun z => X.w283860 s hξ (by rw [hu, z, zero_smul])
  have w253539 : ∏ c, y (χ c) ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ z => w713276 c (by simp [hu, z])
  have := w070694 σ _ S _ _ B Y _ (fun a => .inr (.inl a)) c₁ c₂ im dom L i ((∏ c, y (χ c)) • y ^ (n + 1))
    (fun q => (w ^ e) q.1 * y q.2) p hp (u ^ (Fintype.card γ + (n + 1))) (v ^ e * u) (pow_ne_zero _ u0)
    (funext fun a => by
      simp only [Function.comp, p₁, hu, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, map_mul, map_prod, Pi.pow_apply, map_pow]
      ring)
    (funext fun ⟨b, a⟩ => by
      simp only [Function.comp, p₂, hu, w573381, Pi.smul_apply, smul_eq_mul, map_mul, Pi.pow_apply, map_pow]
      ring)
  have q := v849597 (w ^ e) y
  rw [logHeight_smul_eq_logHeight _ w253539, logHeight_pow] at this
  rw [logHeight_pow] at q
  rw [← Nat.cast_mul, hn]
  push_cast at this ⊢
  linarith

theorem w127848.v021012 (hχ : X.w155511 χ t) (ht : 0 < t) (hk : k ≠ 0) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.domain)
    {u : ℂ} (hu : u ≠ 0) (h : ∀ a, IsAlgebraic ℚ (X.null s ξ a / u)) (w713276 : ∀ c, X.null s ξ (χ c) ≠ 0) (b : β) :
    IsAlgebraic ℚ (X.form s ξ b / u ^ k) := by
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card γ + k = m + 1 := ⟨Fintype.card γ + k - 1, by omega⟩
  obtain ⟨B, Y, c₁, -, im, dom, pt⟩ := X.w433935 (G := fun a x _ => x a ^ m) (H := fun b _ z => z b)
    (fun a => .w596744 a m) .right hm hχ (r := 0) ⟨(1 / 2) ^ m, by positivity, fun s ξ o =>
      (X.lower s ξ o).imp fun a l => by simpa using pow_le_pow_left₀ (by positivity) l m⟩ ht
  obtain ⟨p, hp, p₁, p₂⟩ := pt s ξ hξ
  obtain ⟨G, g₁, g₂, g₃⟩ := w864913 σ _ S _ B Y _ _ im (dom b)
  obtain ⟨Q, q₁, q₂, q₃, w979212⟩ := Y.w140375 ⟨p, hp⟩ _ (by simpa using c₁) g₁ g₃ g₂
  have hp' : (u ^ (m + 1))⁻¹ • p ∈ Y.v439092 := by
    obtain ⟨s, ξ, o, c, c0, rfl⟩ := hp
    exact ⟨s, ξ, o, _, mul_ne_zero (inv_ne_zero (pow_ne_zero _ hu)) c0, smul_smul _ _ _⟩
  have a := w412944 q₁ q₂ (fun d => (q₃ d).v021012) (fun ⟨l, a⟩ => by
    convert ((h l).pow m).mul (h a) using 1
    simp only [Option.elim, Function.comp, Pi.smul_apply, p₂, smul_eq_mul, div_pow]
    field_simp
    ring) (w979212 _ hp')
  have z : IsAlgebraic ℚ (∏ c, X.null s ξ (χ c) / u) :=
    mem_algebraicClosure_iff.1 (prod_mem fun c _ => mem_algebraicClosure_iff.2 (h _))
  convert a.mul z.inv using 1
  have := Finset.prod_ne_zero_iff.2 fun c (_ : c ∈ Finset.univ) => w713276 c
  simp only [Option.elim, Pi.smul_apply, p₁, smul_eq_mul, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, ← hm]
  field_simp
  ring

end w277889
