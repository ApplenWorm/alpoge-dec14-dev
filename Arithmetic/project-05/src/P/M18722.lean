import P.M93345
import P.M49019

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix

variable {g h : ℕ}

def w725534 (Ω : Matrix (Fin g) (Fin g) ℂ) (W : Matrix (Fin h) (Fin h) ℂ) (k : ℕ) : Prop :=
  ∃ r ≤ k, ∃ (A : Fin r → Matrix (Fin h) (Fin g) ℂ) (Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ),
    (∀ i, A i * w382696 Ω = w382696 W * (Φ i).map ((↑) : ℤ → ℂ)) ∧
      ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ

end w595962

end

section

open w403962 w403962.w732699
namespace w595962

open Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def w263432 (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) :
    w340506 (Fin g) →ₗ[ℝ] w340506 (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

private theorem w508178 (a : w340506 (Fin g)) :
    Sum.elim (w263432 Φ a).1 (w263432 Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

private theorem w841710 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ l', w263432 Φ (w099752 l) = w099752 l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)),
    ?_⟩
  ext i
  · exact (congrFun (w508178 Φ _) (.inl i)).trans (by simp [w099752, mulVec, dotProduct])
  · exact (congrFun (w508178 Φ _) (.inr i)).trans (by simp [w099752, mulVec, dotProduct])

private theorem w551886 {A : Matrix (Fin h) (Fin g) ℂ}
    (e : A * w382696 Ω = w382696 W * Φ.map ((↑) : ℤ → ℂ))
    (a : w340506 (Fin g)) : w635763 W (w263432 Φ a) = A *ᵥ w635763 Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : w340506 (Fin n)) :
      w635763 X a = w382696 X *ᵥ w903786 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, w508178, ← mulVec_mulVec]
  congr 1
  ext i
  simp [w903786, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem w826249 (a b : w340506 (Fin g)) :
    w040172 a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [w040172, neg_mulVec, sub_eq_neg_add]

private theorem w252666 {r : ℕ} {Φ : Fin r →
    Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : w340506 (Fin g)) :
    ∑ i, w040172 (w263432 (Φ i) a) (w263432 (Φ i) b) = k ^ 2 * w040172 a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map
    ((↑) : ℤ → ℝ) := e'
  rw [w826249, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec,
    ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w826249, w508178, w508178, m, m, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem w725534.w137852 (s : w725534 Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0)
    (w976298 : w021954 Ω) (hW : w021954 W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : v892385 (Fin g) (2 * k) → ℂ) (s : _ → Fin r →
      v892385 (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * w071700 M Ω b = ∑ d, u d * ∏ i,
        w071700 (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (w971493 hW even_two two_ne_zero 0)
  rw [w944069 hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • w263432 (Φ i)
  have form (a b) : ∑ i, 1 * w040172 (T i a) (T i b) = 1 * w040172 a b := by
    simp only [T, LinearMap.smul_apply, w478646, w844390,
      ← Finset.mul_sum, w252666 hΦ]
    field_simp
  have w499379 := w547856.v227210 w976298 (fun _ => hW) (fun _ =>
    hW.w515119.w360844 hW (w680086 β)) T (fun i =>
      ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by
      rw [LinearMap.smul_apply, w731808, w551886 _ (hA i),
        smul_mulVec]; rfl) form
  choose c hc using w783622 (m := 2 * k) w976298 (even_two_mul k) w499379 fun l =>
    funext fun x => by
    obtain ⟨w, hw⟩ := w182677 β
    have shift (i) :
      w360844 1 (w680086 β) (w498431 W)
      (T i (x + ((2 * k : ℕ) : ℝ) • w099752 l)) =
        w244397 (-(1 * w040172 (T i (((2 * k : ℕ) : ℝ) • w099752 l)) (T i x) : ℝ)) *
          w360844 1 (w680086 β) (w498431 W) (T i x) := by
      obtain ⟨l', e⟩ := w841710 (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • w099752 l) = w099752 ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, w896139]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, w060287 hW, ← w667545,
        ← w928827, ← w928827, ← w478646,
        show (2 : ℝ) • w680086 β = w099752 w from hw,
          w699023, one_mul]
      congr 1
      refine w205253 (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [w360844, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib,
      ← w980224, ← mul_assoc, ← w928827,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel,
        w922061, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (w929528 (m := 2 * k) (F := fun a => ∏ i,
      w360844 1 (w680086 β) (w498431 W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero,
      smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : v892385 (Fin g) (2 * k)) (i) :
    ∃ (u : ℂ) (s : v892385 (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      w360844 1 (w680086 β) (w498431 W)
        (T i (w680086 b - w680086 e + w099752 (w881019 d))) = u *
        w071700 (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ :=
      w841710 (Φ i) ((2 * k : ℤ) • w881019 b + (-M : ℤ) • w881019 e +
      (2 * M * k : ℤ) • w881019 d)
    convert w739495 hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by
      ring⟩ l β
    rw [v422919, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, w340534,
      w340534, w896139, w896139, w896139,
      w881204, w881204]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : w221534 (w680086 b - w680086 e) := by
    simpa [sub_eq_add_neg] using w850087 (w853369 b)
      (w627107 (w853369 e) (-1))
  refine ⟨_, s, fun d =>
    (w749153 (w853369 e) rat (-1)).mul
    ((w749153 (w853369 e)
      (w545310 (w881019 d)) (-2)).mul
      ((w412826 ((w881019 d).1 ⬝ᵥ (w881019 d).2 : ℤ)).mul
      ((w749153 (w545310 (w881019 d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ =>
          hu d i)))), ?_⟩
  have q := congrFun (hc e) (w680086 b - w680086 e)
  simp only [w377745, w007435, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    w732699.w360844.eq_1 1 (w099752 _),
    w732699.w360844.eq_1 1 (w680086 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (w244397 _), ← w928827, neg_mul, neg_add_cancel, w922061,
    one_mul, w071700]

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix Module Height

theorem w807244 {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω) (hM : Even M)
    (M₀ : M ≠ 0) :
    w071700 M Ω ≠ 0 := fun e => w971493 h hM M₀ 0 (funext fun b => by
  rw [w944069 h, w360844, zero_add, show w498431 _ _ = 0 from congrFun e b,
    mul_zero, Pi.zero_apply])

theorem w072379 :
    ∃ H : ℕ → ℕ, Computable H ∧ ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : w644027 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → w021954 W →
      w450381 n W → w725534 z.Ω W k → logHeight z.y ≤ H n := by
  refine ⟨fun n => n * ((2 * n) ^ n * (2 * n) ^ n + n * (2 ^ n * 2 ^ n + n)), by fun_prop, ?_⟩
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.w137852 k₀ hM z.w499241 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.w799957
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => w807244 hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [w010727 hW, e, q, Pi.zero_apply, mul_zero])
  have w568087 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := w706390 (δ := v892385 (Fin h) 2) (ε := v892385 (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • w071700 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero w568087) (w807244 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := w321539 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (v892385 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

end w595962

end
