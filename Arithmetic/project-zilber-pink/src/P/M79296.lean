import P.M90731

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 v080436 Eqv w277309 w962158)
variable {D : w063846} {p n : ℕ}
theorem w354353 (α β : w427199 D.n ℚ) (y : w295602 D.n ℝ) : w933418.v159054 (α * β) y = w933418.v159054 α (w933418.v159054 β y) := by
  unfold w933418.v159054
  rw [mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem w221738 (y : w295602 D.n ℝ) : w933418.v159054 (1 : w427199 D.n ℚ) y = y := by
  unfold w933418.v159054
  rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
theorem w616951 : D.Hom D 1 := ⟨fun x => by simp, fun y h => show w933418.v159054 1 y ∈ D.X by rwa [w221738]⟩
theorem w110854 {α β : w427199 D.n ℚ} (a : D.Hom D α) (b : D.Hom D β) : D.Hom D (α * β) :=
  ⟨fun x => by rw [Matrix.mul_assoc, b.1, ← Matrix.mul_assoc, a.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y h => show w933418.v159054 (α * β) y ∈ D.X by rw [w354353]; exact a.2 _ (b.2 y h)⟩
theorem w150567 : w933418.w940399 D D 1 1 := ⟨one_pos, w616951, 1, w616951, mul_one _, mul_one _, fun i j => by
  constructor <;> simp only [Matrix.one_apply] <;> split_ifs <;> simp⟩
theorem w097091 {α : w427199 D.n ℚ} (a : D.Hom D α) (x z : w295602 D.n ℚ) : ad D.L ℚ (α *ᵥ x) *ᵥ α *ᵥ z = α *ᵥ ad D.L ℚ x *ᵥ z := by
  rw [mulVec_mulVec, mulVec_mulVec, a.1]
theorem w211200 (β : w427199 D.n ℚ) {U : w508236 D.n} {y : w295602 D.n ℝ} (h : y ∈ w398963 U) : w933418.v159054 β y ∈ w398963 (U.map β.mulVecLin) := by
  refine (Submodule.span_le (p := (w398963 (U.map β.mulVecLin)).comap (β.map (Rat.cast : ℚ → ℝ)).mulVecLin)).2 ?_ h
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.subset_span ⟨_, ⟨x, hx, rfl⟩, funext fun i => RingHom.map_mulVec (Rat.castHom ℝ) β x i⟩
variable {α β δ δ' : w427199 D.n ℚ} {𝔱 : w508236 D.n} {x : w295602 D.n ℝ}
theorem w871026.map (h : w871026 D 𝔱 x) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    w871026 D (𝔱.map β.mulVecLin) (w933418.v159054 β x) := by
  refine ⟨⟨b.2 x h.1.1, ?_, w211200 β h.1.2.2⟩, fun z => ⟨?_, fun k => ⟨α *ᵥ z, (h.2 _).2 fun a ha => ?_, ?_⟩⟩⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact ⟨_, h.1.2.1 a ha a' ha', (w097091 b a a').symm⟩
  · rintro ⟨a, ha, rfl⟩ _ ⟨a', ha', rfl⟩
    exact (w097091 b a' a).trans (by rw [(h.2 a).1 ha a' ha', mulVec_zero])
  · have := w097091 b a (α *ᵥ z)
    rw [mulVec_mulVec z β α, e, one_mulVec, show ad D.L ℚ (β *ᵥ a) *ᵥ z = 0 from k _ ⟨a, ha, rfl⟩] at this
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← e', ← mulVec_mulVec, ← this, mulVec_zero]
  · show β *ᵥ α *ᵥ z = z
    rw [mulVec_mulVec, e, one_mulVec]
theorem w036862.map (h : w036862 D 𝔱 δ) (a : D.Hom D α) (b : D.Hom D β) (e : β * α = 1) (e' : α * β = 1) :
    w036862 D (𝔱.map β.mulVecLin) (β * δ * α) := by
  refine ⟨w110854 (w110854 b h.1) a, ?_, ?_⟩
  · rw [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul]
    exact h.2.1
  · rintro _ ⟨z, hz, rfl⟩
    show _ *ᵥ β *ᵥ z = β *ᵥ z
    rw [mulVec_mulVec, Matrix.mul_assoc, e', Matrix.mul_one, ← mulVec_mulVec, h.2.2 z hz]
theorem w036862.mul (h : w036862 D 𝔱 δ) (h' : w036862 D 𝔱 δ') : w036862 D 𝔱 (δ * δ') := ⟨w110854 h.1 h'.1,
  det_mul δ δ' ▸ mul_ne_zero h.2.1 h'.2.1, fun a ha => by rw [← mulVec_mulVec, h'.2.2 a ha, h.2.2 a ha]⟩
theorem w036862.pow (h : w036862 D 𝔱 δ) (k : ℕ) : w036862 D 𝔱 (δ ^ k) := by
  induction k with
  | zero => exact pow_zero δ ▸ ⟨w616951, by simp, fun a _ => one_mulVec a⟩
  | succ k ih => exact pow_succ δ k ▸ ih.mul h
def w391106 {R : Type} [Ring R] {a b : R} (e : b * a = 1) (e' : a * b = 1) : R →+* R where
  toFun z := b * z * a
  map_one' := by rw [mul_one, e]
  map_mul' z z' := by simp only [mul_assoc]; rw [← mul_assoc a b, e', one_mul]
  map_zero' := by simp
  map_add' z z' := by rw [mul_add, add_mul]
theorem w708925 {R : Type} [Ring R] {z : R} {k : ℕ} (hk : 0 < k) (h : IsIntegral ℤ (z ^ k)) : IsIntegral ℤ z :=
  let ⟨f, m, e⟩ := h
  ⟨Polynomial.expand ℤ k f, m.expand hk, by rw [← Polynomial.aeval_def, Polynomial.expand_aeval]; exact e⟩
theorem w962158.mul {N : ℕ} {γ : w427199 n ℚ} (h : w962158 N γ) {k : ℕ} (hk : 0 < k) : w962158 (k * N) γ := by
  obtain ⟨h0, h1, A, B, a, b⟩ := h
  have : ∀ A : w427199 n ℤ, w277309 ((k : ℤ) • A) = (k : ℚ) • w277309 A := fun A => Matrix.ext fun i j => by
    simp only [w277309, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
  exact ⟨Nat.mul_pos hk h0, h1, (k : ℤ) • A, (k : ℤ) • B, by rw [this, a, smul_smul, Nat.cast_mul],
    by rw [this, b, smul_smul, Nat.cast_mul]⟩
theorem w062085 (hp : p.Prime) {N E : ℕ} {γ : w427199 n ℚ} {A : w427199 n ℤ} (h0 : 0 < N) (a : w277309 A = (N : ℚ) • γ) (hE : N ≤ p ^ E)
    (h : ∀ q : w661628 p, w153377 q 1 (w342685 p γ)) : ∃ B, w277309 B = ((p ^ E : ℕ) : ℚ) • γ := by
  have : ∀ i j, ∃ k, p ^ E = (γ i j).den * k := fun i j => by
    have h1 := Nat.eq_prime_pow_of_unique_prime_dvd (p := p) (γ i j).den_ne_zero fun {l} hl e => by_contra fun e' =>
      w454609 (h ⟨⟨l, hl⟩, e'⟩ i j) e
    have h2 : γ i j = Rat.divInt (A i j) N := by
      rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast h0.ne'), mul_comm]
      exact (congrFun (congrFun a i) j).symm
    have h3 : (γ i j).den ≤ N := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 (h2 ▸ Rat.den_dvd _ _))
    rw [h1] at h3 ⊢
    exact pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).1 (h3.trans hE))
  choose k hk using this
  refine ⟨.of fun i j => (γ i j).num * k i j, Matrix.ext fun i j => ?_⟩
  simp only [w277309, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, of_apply, Int.cast_mul, Int.cast_natCast,
    ← Rat.mul_den_eq_num]
  rw [hk i j, Nat.cast_mul]
  ring
theorem w226603 {γ : w427199 n ℚ} (h : γ.det ≠ 0) {a : w427199 n (w119390 p)} (e : w342685 p γ * a = 1) : w342685 p γ⁻¹ = a := by
  rw [← Matrix.mul_one (w342685 p γ⁻¹), ← e, ← Matrix.mul_assoc, ← w439922, nonsing_inv_mul _ (Ne.isUnit h), w410623, Matrix.one_mul]

theorem w414273 {C : D.v410370} {v : w793557 p} [Fact p.Prime] {r₀ c F E N₀ d₀ : ℕ} {y : w295602 D.n ℝ} {u : ℕ → w427199 D.n ℤ} {w : ℕ → w473129 D.n}
    {γ γ' a w' : w427199 D.n (w119390 p)} {δ₀ : w427199 D.n ℚ} (hr : v080436 p (3 * r₀)) (hu : w977758 u γ) (hw : w977758 (fun M => (w M).1) w')
    (e : γ * γ' = 1) (hγ : ∀ q, w153377 q 1 γ') (e₁ : a * w' = 1) (ha : ∀ q, w153377 q 1 a) (m : w871026 D 𝔱 x)
    (ta : ∀ z ∈ 𝔱, γ *ᵥ w' *ᵥ w929975 p z = w' *ᵥ w929975 p z) (i₀ : w036862 D 𝔱 δ₀) (n₀ : w962158 N₀ δ₀) (fx : ∀ z, δ₀ *ᵥ z = z ↔ z ∈ 𝔱)
    (sep : (minpoly ℚ δ₀).Separable ∧ D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱)
    (den : ∀ δ (N : ℕ), w036862 D 𝔱 δ → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → ∃ d ≤ d₀, w962158 (d * N) δ)
    (i : w036862 D 𝔱 δ) (int : IsIntegral ℤ ((p : ℚ) ^ c • δ)) (hF : 0 < F) (w772004 : w' * w342685 p (δ ^ F) = γ ^ (c * F) * w')
    (w694113 : ∀ q : w661628 p, q.1.1 ∣ 3 * r₀ → (w' * w342685 p δ).map (· q) = (γ ^ c * w').map (· q))
    (st : ∀ M, v080436 p M → w M ∈ D.w499190 3 ∧ w692049.v155653 C v E M y (v089970 (w M) x) ∧ w692049.v155653 C v E M (v089970 (w M) x) y)
    (b₁ : N₀ ≤ E) (b₂ : d₀ * p ^ c ≤ E) (b₃ : d₀ + (c + 1) * F ≤ E) : w306800.w528174 C v r₀ y u c E F x w 𝔱 δ₀ δ := by
  have hp : p.Prime := Fact.out
  have e₂ : w' * a = 1 := mul_eq_one_comm.1 e₁
  have key : ∀ M (k : ℕ) (z : w427199 D.n ℚ) (q : w661628 p), v080436 p M → (w' * w342685 p z).map (· q) = (γ ^ k * w').map (· q) →
      w153377 q 1 (w342685 p z) ∧ w153377 q ‖(M : ℚ_[q.1.1])‖ (w342685 p (w277309 (w M).1 * z) - w342685 p (w277309 (u M ^ k * (w M).1))) := fun M k z q l h => by
    have h0 : w153377 q ‖(M : ℚ_[q.1.1])‖ (w' * w342685 p z - γ ^ k * w') := fun i j => by
      exact (norm_eq_zero.2 (sub_eq_zero.2 (congrFun (congrFun h i) j))).trans_le (norm_nonneg _)
    have h1 : w153377 q 1 (w342685 p z) := by
      rw [← Matrix.one_mul (w342685 p z), ← e₁, Matrix.mul_assoc]
      exact (ha q).w078504 (h0.w471698 (w968726 q M) ((hu.int.pow k).w078504 hw.int))
    have h2 := w206640.1 (hw M l.1 l.2.2) q
    refine ⟨h1, ?_⟩
    rw [w418333, w324053, w439922, w439922, w904070]
    exact ((h2.w040872 (w238908 (norm_nonneg _)) (norm_nonneg _) (w688415 _) h1).trans h0).trans
      (((w206640.1 (hu M l.1 l.2.2) q).v100079 (norm_nonneg _) (w688415 _) hu.int k).w040872 h2 (norm_nonneg _)
        ((w688415 _).pow k) hw.int).symm
  refine ⟨⟨m.1, m.2, fun z => (fx z).symm⟩, ⟨i₀.1, N₀, b₁, n₀⟩, sep, fun M l => ⟨(st M l).1, fun M' l' d => ?_⟩,
    ⟨hF, by nlinarith, i.1, i.2.2, ?_, ?_, int, fun M l => w557443 l.1 (w206640.2 fun q => (key M _ _ q l (by rw [w772004])).2)⟩,
    fun j => ?_, fun M l => (st M l).2, fun M l z hz k => ?_⟩
  · exact w151568 l.1 l.2.2 (w206640.2 fun q => (w206640.1 (hw M l.1 l.2.2) q).trans
      ((w206640.1 (hw M' l'.1 l'.2.2) q).mono (w631263 q d)).symm)
  · obtain ⟨d, h1, h2⟩ := den δ (p ^ c) i (pow_pos hp.pos c) (by exact_mod_cast int)
    exact ⟨_, (Nat.mul_le_mul_right _ h1).trans b₂, h2⟩
  · obtain ⟨d, h1, h2, h3, A, B, hA, hB⟩ := den (δ ^ F) (p ^ (c * F)) (i.pow F) (pow_pos hp.pos _)
      (by rw [Nat.cast_pow, pow_mul, ← smul_pow]; exact int.pow F)
    have h4 : d * p ^ (c * F) ≤ p ^ E := (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right hp.pos (by nlinarith))
    obtain ⟨A', hA'⟩ := w062085 hp h2 hA h4 fun q => (key _ _ _ q hr (by rw [w772004])).1
    obtain ⟨B', hB'⟩ := w062085 hp h2 hB h4 fun q => by
      rw [w226603 h3 (a := a * γ' ^ (c * F) * w') (mul_eq_one_comm.1 (by
        rw [Matrix.mul_assoc, w772004, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ w',
          ← (show Commute γ' γ from (mul_eq_one_comm.1 e).trans e.symm).mul_pow, mul_eq_one_comm.1 e, one_pow,
          Matrix.one_mul, e₁]))]
      exact ((ha q).w078504 ((hγ q).pow _)).w078504 hw.int
    exact ⟨pow_pos hp.pos E, h3, A', B', hA', hB'⟩
  · have l : v080436 p ((3 * r₀) ^ (j + 1)) := ⟨pow_pos hr.1 _, hr.2.1.trans (dvd_pow_self _ j.succ_ne_zero), hr.2.2.pow_left _⟩
    obtain ⟨d, A, -, h1, h2⟩ := w876982 {q : w661628 p | q.1.1 ∣ 3 * r₀} l.1 fun q hq => w391579 _ _ ▸ (key _ c δ q l (w694113 q hq)).2
    refine ⟨d, A, Nat.coprime_of_dvd fun k hk h3 h4 => h1 ⟨⟨k, hk⟩, fun h5 => ?_⟩ h4 h3, h2⟩
    exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hr.2.2 h4 (dvd_of_eq h5))
  · let Z : w427199 D.n ℤ := .of fun i _ => z i
    have h1 : γ * (w' * w342685 p (w277309 Z)) = w' * w342685 p (w277309 Z) := Matrix.ext fun i _ => congrFun (ta _ hz) i
    refine w151568 (A := u M * ((w M).1 * Z)) (B := (w M).1 * Z) l.1 l.2.2 (w206640.2 fun q => ?_) k k
    have h2 := (w206640.1 (hw M l.1 l.2.2) q).w040872 (w238908 (norm_nonneg _)) (norm_nonneg _) (w688415 _) (w688415 Z)
    rw [w418333, w418333, w439922, w439922]
    exact ((w206640.1 (hu M l.1 l.2.2) q).w040872 h2 (norm_nonneg _) (w688415 _) (hw.int.w078504 (w688415 Z))).trans (h1.symm ▸ h2.symm)

end w581521.w380013
