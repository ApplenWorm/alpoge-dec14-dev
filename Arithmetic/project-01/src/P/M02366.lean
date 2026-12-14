import P.M24443
set_option autoImplicit false

noncomputable section
open MvPolynomial w341306
namespace w675311.w650336
variable {N n d a b e : ℕ} {L k : Type} [Field L] [Field k] {I : Ideal (v288669 N L)} {γ : w915440 N n a L} {φ : L →+* k} {x : Fin N → k}
  {w : Fin (n + 1) → Fin N → k} {c : k}

theorem v759039 {O : ValuationSubring L} {O' : ValuationSubring k} (h : O'.comap φ = O) {p q : L} (e : O'.valuation (φ p) ≤ O'.valuation (φ q)) :
    O.valuation p ≤ O.valuation q := by
  obtain ⟨z, hz⟩ := (O'.valuation_le_iff _ _).1 e
  by_cases q0 : q = 0
  · have : p = 0 := φ.injective (by rw [← hz, q0]; simp)
    rw [this, q0]
  · refine (O.valuation_le_iff _ _).2 ⟨⟨p / q, ?_⟩, div_mul_cancel₀ p q0⟩
    rw [← h, ValuationSubring.mem_comap, map_div₀, ← hz, mul_div_cancel_right₀ _ ((map_ne_zero φ).2 q0)]
    exact z.2

theorem w015611 {m : ℕ} (O : ValuationSubring k) {A : Matrix (Fin m) (Fin m) k} (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)

theorem v563462 (vb : w968928) (can : w487496 n a b e I γ) (v : Val e γ φ x w c) (s : k) :
    Val e γ φ (s • x) w (s ^ (a * (n + 1) + b) * c) := fun l S => by
  have q : ∀ t, (Matrix.of fun i j => (s • w i) (S t j)).det = s ^ (n + 1) * (Matrix.of fun i j => w i (S t j)).det := fun t => by
    have := Matrix.det_smul (Matrix.of fun i j => w i (S t j)) s
    rw [Fintype.card_fin] at this
    exact this
  rw [((vb N n a e L k γ φ x w).2.2 b I can).1 c s v l S, Finset.prod_congr rfl fun t _ => q t, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  ring

theorem top (O : ValuationSubring k) (h : x ≠ 0) :
    ∃ l, x l ≠ 0 ∧ (∀ i, O.valuation (x i) ≤ O.valuation (x l)) ∧ ((x l)⁻¹ • x) l = 1 ∧ ∀ i, ((x l)⁻¹ • x) i ∈ O := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have : Nonempty (Fin N) := ⟨j⟩
  obtain ⟨l, hl⟩ := Finite.exists_max fun i => O.valuation (x i)
  have z : x l ≠ 0 := fun z => hj (by simpa [z] using hl j)
  refine ⟨l, z, hl, inv_mul_cancel₀ z, fun i => ?_⟩
  obtain ⟨t, ht⟩ := (O.valuation_le_iff _ _).1 (hl i)
  rw [Pi.smul_apply, smul_eq_mul, ← ht, mul_comm, mul_inv_cancel_right₀ z]
  exact t.2

theorem up (vb : w968928) (O : ValuationSubring k) (can : w487496 n a b e I γ) (hγ : ∀ l S α, φ ((γ l S).coeff α) ∈ O) (x0 : x ≠ 0)
    (hx : ∀ i, x i ∈ O) {S : Fin (n + 1) → Fin N} (hS : (Matrix.of fun i j => w i (S j)) = 1) (v : Val e γ φ x w c) : c ∈ O := by
  obtain ⟨l, z, -, o, m⟩ := top O x0
  have q := v563462 vb can v (x l)⁻¹ l fun _ => S
  simp only [o, hS, Matrix.det_one, Finset.prod_const_one, one_pow, mul_one] at q
  have : c = x l ^ (a * (n + 1) + b) * eval₂ φ ((x l)⁻¹ • x) (γ l fun _ => S) := by
    rw [q, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ z, one_pow, one_mul]
  rw [this]
  exact mul_mem (pow_mem (hx l) _) (eval₂_mem (fun α _ => hγ _ _ α) m)

theorem v784864 (r r' c c₀ Y Z s y : k) (K : ℕ) (h : s * y = 1) : r * r' ^ K * c * Y * Z * c₀ = r * (s ^ K * (c₀ * c) * Y * Z) * (r' * y) ^ K := by
  have q : s ^ K * y ^ K = 1 := by rw [← mul_pow, h, one_pow]
  rw [mul_pow]
  linear_combination (-(r * r' ^ K * c * Y * Z * c₀)) * q

theorem low (vb : w968928) (O : ValuationSubring k) (can : w487496 n a b e I γ) {D₁ D₂ c₀ : k} (v : Val e γ φ x w (c₀ * c)) (hw : ∀ i j, w i j ∈ O)
    (hc : c ∈ O) (x0 : x ≠ 0) (i : Fin N) (h1 : O.valuation D₁ ≤ O.valuation (x i)) (h2 : ∀ s : k, s ≠ 0 → (∀ i, (s • x) i ∈ O) →
      (∃ i, O.valuation ((s • x) i) = 1) → ∃ l S, O.valuation D₂ ≤ O.valuation (eval₂ φ (s • x) (γ l S))) :
    O.valuation (D₂ * D₁ ^ (a * (n + 1) + b)) ≤ O.valuation c₀ := by
  obtain ⟨p, z, t, o, m⟩ := top O x0
  obtain ⟨l, S, h⟩ := h2 _ (inv_ne_zero z) m ⟨p, by rw [o, map_one]⟩
  rw [v563462 vb can v _ l S] at h
  obtain ⟨r, hr⟩ := (O.valuation_le_iff _ _).1 h
  obtain ⟨r', hr'⟩ := (O.valuation_le_iff _ _).1 (h1.trans (t i))
  refine (O.valuation_le_iff _ _).2 ⟨⟨_, mul_mem (mul_mem (mul_mem (mul_mem r.2 (pow_mem r'.2 (a * (n + 1) + b))) hc) (pow_mem (m l) e))
    (prod_mem (t := Finset.univ) fun t _ => w015611 O (A := Matrix.of fun i j => w i (S t j)) fun i j => hw _ _)⟩, ?_⟩
  exact (v784864 _ _ _ _ _ _ _ _ _ (inv_mul_cancel₀ z)).trans (by rw [hr, hr'])

theorem w440550 (st : w519771) (h : w887255 n d a b I) : v609327 (I.map (map (RingHom.id L))) = I := by
  have e : (map (RingHom.id L) : v288669 N L →+* v288669 N L) = RingHom.id _ := RingHom.ext map_id
  have i : I = v609327 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext h.cut
  rw [e, Ideal.map_id]
  exact (congrArg v609327 i).trans ((st N L _).2.1.trans i.symm)

end w675311.w650336
