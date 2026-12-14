import P.M49118

namespace w595962

open Matrix w807688 w357067.w664428 CategoryTheory

variable {K : w870640} {A B : w589644 K} {e : w340002 →+* ℂ} {g g' : ℕ}

abbrev w633309 (φ : w207321 A →+ w207321 B) : Prop := v790910.w921563 (A := w321856 A) (B := w321856 B) φ

private theorem v439727 : Function.Injective (w300491.map A e rfl : w207321 A →+ _) := v790910.w350878 (w321856 A) e rfl

namespace w683817

private theorem w227578 (F : w683817 A e g) (F' : w683817 B e g') {φ : w207321 A →+ w207321 B}
    (h : w633309 φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, w300491.map A e rfl P = F.exp z →
      w300491.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ := w035832 (A := w321856 A) (B := w321856 B) (e := e) (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
    ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩
  exact ⟨T, fun P z p => (v790910.w588463.v249376 h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem w364122 [NumberField K] (F : w683817 A e g) (F' : w683817 B e g') {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) : ∃ φ : w207321 A →+ w207321 B, w633309 φ ∧
      ∀ P z, w300491.map A e rfl P = F.exp z → w300491.map B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact w302840 (A := w321856 A) (B := w321856 B) (u := F.exp) (u' := F'.exp)
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩ k

variable (F : w683817 A e g) (F' : w683817 B e g) {a a' : Matrix (v589840 g) (v589840 g) ℤ} {φ φ' : w207321 A →+ w207321 B}

def w433431 (φ : w207321 A →+ w207321 B) (a : Matrix (v589840 g) (v589840 g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem w044188 {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, w300491.map A e rfl P = F.exp z → w300491.map B e rfl (φ P) = F'.exp (T *ᵥ z)) : w433431 F F' φ a :=
  fun q => v439727 (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem w546581 [NumberField K] (h : v551114 F.complex F'.complex a) :
    ∃ φ, w633309 φ ∧ w433431 F F' φ a := by
  obtain ⟨T, hT⟩ := (w072622 F.w154870 F'.w154870).1 h
  obtain ⟨φ, p, k⟩ := w364122 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, w044188 F F' hT k⟩

theorem w228207 (h : w633309 φ) : ∃ a, v551114 F.complex F'.complex a ∧ w433431 F F' φ a := by
  obtain ⟨T, k⟩ := w227578 F F' h
  choose c hc using fun l : v589840 g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (w072622 F.w154870 F'.w154870).2 ⟨T, hT⟩, w044188 F F' hT k⟩

theorem w405378 {P : w207321 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : v589840 g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.w930496.surj (w300491.map A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m, v439727 (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem w951574 (h : w433431 F F' φ a) (h' : w433431 F F' φ' a') (s : v419327 K) :
    w290905 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : v589840 g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (v589840 g) (v589840 g) ℤ) (N : ℚ) (m : v589840 g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N := fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (v589840 g) (v589840 g) ℤ) (N : ℕ+) (m : v589840 g → ℤ), (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → w200342)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (v589840 g) (v589840 g) w200342), (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : v589840 g → ℤ), s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → w200342)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → w200342) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) := fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i => (m i : ZMod N)) i)
    rw [(F.w151986 s N m n).2 (funext hn).symm, h, h', div, div, F'.w151986, cast, cast, funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem v378741 {b : Matrix (v589840 g) (v589840 g) ℤ} {ψ : w207321 B →+ w207321 A} (p : w633309 φ)
    (q : w633309 ψ) (h : w433431 F F' φ a) (k : w433431 F' F ψ b) (one : b * a = 1) (P : w207321 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (w136485 (q.comp p) (v790910.w967872 _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.w405378 t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end w683817

open w683817 in
theorem w842965 : v314152 := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.w546581 F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.w228207 F' (v790910.w561542.w985654 p s)
    exact ⟨a', l', (w951574 h h' s).2 fun N m => congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (v589840 g) (v589840 g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 := fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.w546581 F (a := b) (by
    rw [v551114, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left, Matrix.one_mul])
  have smul : ∀ (s : v419327 K) P, φ (s • P) = s • φ P := fun s P => by
    have := w136485 (v790910.w561542.w985654 p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.w405378 t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (w951574 h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := v378741 p q h k left
  have two := v378741 q p k h right
  have w687812 : ∀ (s : v419327 K) P, ψ (s • P) = s • ψ P := fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ := v790910.w671985.w362751 (A := w321856 A) (B := w321856 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ := v790910.w671985.w362751 (A := w321856 B) (B := w321856 A) (φ := ψ) ⟨q, w687812⟩
  refine ⟨⟨f, f', v790910.w671985.v849161 (A := w321856 A) (B := w321856 A) fun P => ?_,
    v790910.w671985.v849161 (A := w321856 B) (B := w321856 B) fun P => ?_⟩, φ, hf, h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end w595962
