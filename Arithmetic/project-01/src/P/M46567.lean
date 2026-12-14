import P.M79279

set_option autoImplicit false
noncomputable section
open MvPolynomial Set w341306

namespace w675311.B.w406518
section one
variable {N n c : ℕ} {A K : Type} [CommRing A] [Field K]

def v409239 {R : Type} [CommRing R] (w : Fin (n + 1) → Fin N → R) (T : Fin (n + 1) → Fin N) : R := (Matrix.of fun a b => w a (T b)).det
def w364621 {R : Type} [CommRing R] (φ : A →+* R) (x : Fin N → R) (G : Fin c → v288669 N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) : Fin (n + 1) → Fin N → R :=
  fun a j => eval₂ φ x (w627130 G κ (μ a) (X j))

theorem w439131 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (φ : A →+* R) (x : Fin N → R) (G : Fin c → v288669 N A) (κ : Fin c → Fin N) (μ T : Fin (n + 1) → Fin N) :
    f (v409239 (w364621 φ x G κ μ) T) = v409239 (w364621 (f.comp φ) (f ∘ x) G κ μ) T := by
  rw [v409239, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => eval₂_comp_left f φ x _)

theorem w044709 (cr : w199437) (φ : A →+* K) (x : Fin N → K) (G : Fin c → v288669 N A) {κ : Fin c → Fin N} {μ : Fin (n + 1) → Fin N} (inj : Function.Injective μ)
    (h : ∀ j, j ∉ range κ ↔ j ∈ range μ) (m0 : eval₂ φ x (v015178 G id κ) ≠ 0) (w : Fin (n + 1) → Fin N → K) (t : ∀ a i, ∑ j, eval₂ φ x (pderiv j (G i)) * w a j = 0)
    (T : Fin (n + 1) → Fin N) : eval₂ φ x (v015178 G id κ) ^ (n + 1) * v409239 w T = v409239 w μ * v409239 (w364621 φ x G κ μ) T := by
  have em : eval₂ φ x (v015178 G id κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G i))).det := RingHom.map_det (eval₂Hom φ x) _
  have w492569 : Function.Injective κ := fun a b e => by_contra fun u => m0 (em.trans (Matrix.det_zero_of_column_eq u fun i => by simp only [Matrix.of_apply, e]))
  have key : ∀ a j, eval₂ φ x (v015178 G id κ) * w a j - ∑ b, w a (μ b) * w364621 φ x G κ μ b j = 0 := fun a => by
    have off : ∀ j ∉ range κ, eval₂ φ x (v015178 G id κ) * w a j - ∑ b, w a (μ b) * w364621 φ x G κ μ b j = 0 := fun j u => by
      obtain ⟨b, rfl⟩ := (h j).1 u
      rw [Finset.sum_eq_single b (fun b' _ v => by rw [w364621, (cr N c A G κ _).2.2.1 _ u, ite_eq_right fun e => v (inj e).symm, eval₂_zero, mul_zero]) (by simp), w364621,
        (cr N c A G κ _).2.2.1 _ u, ite_eq_left rfl, mul_comm, sub_self]
    have z : ∀ b i, ∑ j, eval₂ φ x (pderiv j (G i)) * w364621 φ x G κ μ b j = 0 := fun b i => by
      have := congrArg (eval₂Hom φ x) (((cr N c A G κ (μ b)).1 (G i)).symm.trans ((cr N c A G κ (μ b)).2.1 i))
      simpa only [map_sum, map_mul, map_zero, coe_eval₂Hom, w364621] using this
    have := Matrix.eq_zero_of_mulVec_eq_zero (em ▸ m0) (v := fun s => eval₂ φ x (v015178 G id κ) * w a (κ s) - ∑ b, w a (μ b) * w364621 φ x G κ μ b (κ s)) (funext fun i => by
      refine (Fintype.sum_of_injective κ w492569 _ (fun j => eval₂ φ x (pderiv j (G i)) * (eval₂ φ x (v015178 G id κ) * w a j - ∑ b, w a (μ b) * w364621 φ x G κ μ b j))
        (fun j u => mul_eq_zero_of_right _ (off j u)) fun _ => rfl).trans ?_
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (eval₂ φ x (pderiv _ _))]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, t, z, mul_zero, Finset.sum_const_zero, sub_self, Pi.zero_apply])
    intro j
    by_cases u : j ∈ range κ
    · obtain ⟨s, rfl⟩ := u
      exact congrFun this s
    · exact off j u
  rw [v409239, v409239, v409239, ← Matrix.det_mul, ← Fintype.card_fin (n + 1) |> congrArg (eval₂ φ x (v015178 G id κ) ^ ·), ← Matrix.det_smul]
  exact congrArg _ (Matrix.ext fun a b => sub_eq_zero.1 (key a (T b)))

theorem inj {l : Fin N} {S : Fin n → Fin N} {κ : Fin (N - (n + 1)) → Fin N} (le : n + 1 ≤ N) (h : ∀ i, i ∈ range κ ↔ i ≠ l ∧ i ∉ range S) :
    Function.Injective (Fin.cons l S : Fin (n + 1) → Fin N) ∧ ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := by
  have a : ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := fun j => by
    rw [h, Fin.range_cons, mem_insert_iff]
    tauto
  refine ⟨((Fintype.bijective_iff_surjective_and_card (Sum.elim (Fin.cons l S : Fin (n + 1) → Fin N) κ)).2 ⟨fun j => ?_, by simp [le]⟩).1.comp Sum.inl_injective, a⟩
  by_cases u : j ∈ range κ
  · exact u.elim fun s e => ⟨.inr s, e⟩
  · exact ((a j).1 u).elim fun s e => ⟨.inl s, e⟩

theorem w683382 {r : ℕ} (M : Fin r × Fin n → Fin r × Fin n → K) (h : ∀ u v, u.1 ≠ v.1 → M u v = 0) : (Matrix.of M).det = ∏ i, (Matrix.of fun a b => M (i, a) (i, b)).det := by
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _)]
  refine congrArg _ (Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_)
  rcases eq_or_ne i j with rfl | u
  · exact (Matrix.blockDiagonal_apply_eq (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b i).symm
  · exact (h _ _ u).trans (Matrix.blockDiagonal_apply_ne (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b u).symm

variable {k : Type} [Field k] [Algebra k K]
def w285451 (D : Fin n → Derivation k K K) (x : Fin N → K) : Fin (n + 1) → Fin N → K := Fin.cons x fun a j => D a (x j)

theorem w479638 (D : Fin n → Derivation k K K) (x : Fin N → K) {l : Fin N} (x0 : x l ≠ 0) (S : Fin n → Fin N) :
    v409239 (w285451 D x) (Fin.cons l S) = x l ^ (n + 1) * (Matrix.of fun a b => D a (x (S b) / x l)).det := by
  have a : (Matrix.of fun a b => D a (x (S b) / x l)).det = v409239 (w285451 D fun j => x j / x l) (Fin.cons l S) := by
    rw [v409239, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [w285451, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, div_self x0, Derivation.map_one_eq_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    rfl
  rw [a, v409239, v409239, ← Fintype.card_fin (n + 1) |> congrArg (x l ^ ·), ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun a => D a (x l) / x l) 0 rfl fun a b => ?_
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  generalize (Fin.cons l S : Fin (n + 1) → Fin N) b = j
  cases a using Fin.cases with
  | zero => simp [w285451, mul_div_cancel₀ _ x0]
  | succ a =>
    have := (D a).leibniz (x l) (x j / x l)
    rw [mul_div_cancel₀ _ x0, smul_eq_mul, smul_eq_mul] at this
    simp only [w285451, Fin.cons_succ, Fin.cons_zero, this]
    field_simp

theorem v833398 (D : Fin n → Derivation k K K) (φ : A →+* K) (h : ∀ a c, D a (φ c) = 0) (x : Fin N → K) {f : v288669 N A} {d : ℕ} (hf : f.IsHomogeneous d) (z : eval₂ φ x f = 0)
    (a : Fin (n + 1)) : ∑ j, eval₂ φ x (pderiv j f) * w285451 D x a j = 0 := by
  cases a using Fin.cases with
  | zero =>
    have := congrArg (eval₂Hom φ x) hf.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X, z, smul_zero] at this
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
  | succ a =>
    have e : ∀ g : v288669 N A, ∑ j, eval₂ φ x (pderiv j g) * D a (x j) = D a (eval₂ φ x g) := fun g => by
      induction g using MvPolynomial.induction_on with
      | C b => simp [h]
      | add p q hp hq => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, hp, hq]
      | mul_X p i hp =>
        simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hp]
        rw [Finset.sum_eq_single i (fun j _ u => by rw [pderiv_X_of_ne u.symm, eval₂_zero, zero_mul]) (by simp), pderiv_X_self, eval₂_one, one_mul]
    exact (e f).trans (by rw [z, map_zero])

theorem v081207 (φ : A →+* K) {f : v288669 N A} {d : ℕ} (h : f.IsHomogeneous d) (t : K) (x : Fin N → K) : eval₂ φ (t • x) f = t ^ d * eval₂ φ x f := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have : ∑ i ∈ α.support, α i = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 m)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem v817012 {B J : Type} [CommRing B] (f : A →+* B) (G : J → v288669 N A) (ι : Fin c → J) (κ : Fin c → Fin N) : v015178 (w910061 f G) ι κ = map f (v015178 G ι κ) := by
  rw [v015178, v015178, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => pderiv_map)

theorem w405995 {I : Type} [Fintype I] (B : I → ℝ) (c : I → ℕ) : ∃ (B' : ℝ) (c' : ℕ), ∀ T : ℝ, 1 ≤ T → 0 ≤ B' * T ^ c' ∧ ∀ i, B i * T ^ c i ≤ B' * T ^ c' :=
  ⟨∑ i, |B i|, ∑ i, c i, fun T h => ⟨by positivity, fun i => mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    (pow_le_pow_right₀ h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)⟩⟩

theorem fin {u m a μ a' b b' : ℂ} {t B : ℝ} (m0 : m ≠ 0) (h1 : m * a = μ * a') (h2 : m * b = μ * b') (l : ‖b‖ ≤ t) (t0 : 0 < t) (w858269 : 0 ≤ B) (h : ‖u * a'‖ * t ≤ B * ‖b'‖) : ‖u * a‖ ≤ B := by
  refine le_of_mul_le_mul_right (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 m0)) t0
  calc ‖m‖ * (‖u * a‖ * t) = ‖μ‖ * (‖u * a'‖ * t) := by rw [← mul_assoc, ← mul_assoc, ← norm_mul, ← norm_mul, mul_left_comm, h1, mul_left_comm]
    _ ≤ ‖μ‖ * (B * ‖b'‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖m‖ * (B * ‖b‖) := by rw [mul_left_comm, ← norm_mul, ← h2, norm_mul, mul_left_comm]
    _ ≤ _ := by gcongr
end one
section two
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem w979008 (dom : v441415) [Algebra k ℂ] {R ι κ : Type} [CommRing R] [Algebra k R] [Finite ι] [Finite κ] (ρ : R →ₐ[k] K) (y : ι → R) (f : R) (g : κ → R)
    (h : ∀ O : ValuationSubring K, Over k O → (∀ i, ρ (y i) ∈ O) → ∃ j, O.valuation (ρ f) ≤ O.valuation (ρ (g j))) :
    ∃ (B : ℝ) (c : ℕ), ∀ (χ : R →ₐ[k] ℂ) (T : ℝ), (∀ q, ρ q = 0 → χ q = 0) → 1 ≤ T → (∀ i, ‖χ (y i)‖ ≤ T) → ∃ j, ‖χ f‖ ≤ B * T ^ c * ‖χ (g j)‖ := by
  obtain ⟨B, c, hB⟩ := dom k K ι κ _ _ _ h
  refine ⟨B, c, fun χ T z T1 hT => ?_⟩
  obtain ⟨φ, e⟩ : ∃ φ : ρ.range →ₐ[k] ℂ, ∀ q, φ (ρ.rangeRestrict q) = χ q :=
    ⟨AlgHom.liftOfSurjective _ ρ.rangeRestrict_surjective χ fun q u => z q (congrArg Subtype.val u), fun q => AlgHom.liftOfSurjective_apply _ _ _ _ q⟩
  simpa only [e] using hB ρ.range φ (fun i => ρ.rangeRestrict (y i)) (ρ.rangeRestrict f) (fun j => ρ.rangeRestrict (g j)) T (fun _ => rfl) rfl (fun _ => rfl) T1 (by simpa only [e] using hT)

theorem w479701 (w916319 : w826678) {N n d r p : ℕ} {E A J : Type} [Field E] [CommRing A] [Fintype J] [Algebra E K] {f : A →+* E} {G : J → v288669 N A} {x : Fin r → Fin N → K}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k K K} {ω : K} (w628036 : v607959 d (w910061 f G) x D ω) (w357546 : w128340 n d 0 0 G) {O : ValuationSubring K} (hO : ∀ a, (algebraMap E K).comp f a ∈ O)
    (int : w322511 (algebraMap E K) (w910061 f G) x D 1 ω O) {t : Fin r → K} (t0 : ∀ i, t i ≠ 0) (s : Fin r → Fin N) : ∃ T : Fin r → Fin (n + 1) → Fin N,
      O.valuation (ω * ∏ i, (t i • x i) (s i) ^ (n + 1)) ≤ O.valuation (∏ i, v409239 (w285451 (fun a => D (.inr (i, a))) (t i • x i)) (T i)) := by
  choose l hl using fun i => @Finite.exists_max _ _ _ ⟨s i⟩ _ fun j => O.valuation (x i j)
  have x0 : ∀ i, x i (l i) ≠ 0 := fun i e => (w628036.on i).1 (funext fun j => O.valuation.zero_iff.1 (le_zero_iff.1 ((hl i j).trans_eq (by rw [e, map_zero]))))
  have m : ∀ i j, x i j / x i (l i) ∈ O := fun i j => (O.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hl i j) zero_le)
  have ev : ∀ i (g : v288669 N A), O.subtype (eval₂ (((algebraMap E K).comp f).codRestrict O hO) (fun j => ⟨_, m i j⟩) g) = eval₂ (algebraMap E K) ((x i (l i))⁻¹ • x i) (map f g) := fun i g =>
    (eval₂_comp_left _ _ _ _).trans ((congrArg (eval₂ _ · g) (funext fun j => div_eq_inv_mul _ _)).trans (eval₂_map f _ (algebraMap E K) g).symm)
  obtain ⟨h1, -, e, γ, can⟩ := w357546
  choose S ι κ _ u c using fun i => w916319 N n 0 0 e d A O J (((algebraMap E K).comp f).codRestrict O hO) G γ (l i) (fun j => ⟨_, m i j⟩) h1 can (Subtype.ext (div_self (x0 i))) fun j =>
    Subtype.ext ((ev i _).trans ((v081207 _ ((h1 j).map f) _ _).trans (mul_eq_zero_of_right _ ((w628036.on i).2 _ (Ideal.subset_span ⟨j, rfl⟩)))))
  have a := int l S ι κ fun i => ⟨c i, x0 i, m i, by rw [v817012, ← ev]; exact (O.valuation_eq_one_iff _).1 (u i)⟩
  rw [pow_one, w683382 _ fun u v w => by rw [Derivation.leibniz_div, w628036.w683382 u _ _ w, w628036.w683382 u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero]] at a
  refine ⟨fun i => Fin.cons (l i) (S i), ?_⟩
  rw [Finset.prod_congr rfl fun i _ => w479638 _ (t i • x i) (mul_ne_zero (t0 i) (x0 i)) (S i), Finset.prod_mul_distrib, map_mul, map_mul, mul_comm, map_prod, map_prod]
  refine mul_le_mul' (Finset.prod_le_prod fun i _ => ?_) (a.trans_eq (congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ (Matrix.ext fun a b => congrArg _ (mul_div_mul_left _ _ (t0 i)).symm))))
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_mul]
  exact pow_le_pow_left' (mul_le_mul' le_rfl (hl i _)) _

variable {σ : v088177} {A : Type} [CommRing A] [Algebra k A] (P : w689945 σ A) (β : Fin σ.q)
def w656176 : Option (Fin σ.r × Fin σ.N) → v288669 σ.N' A := fun s => s.elim (P.u β) fun v => P.ψ β v.1 v.2
def w687699 (φ : A →ₐ[k] K) (w : Fin σ.N' → K) : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A →ₐ[k] K :=
  aevalTower φ fun s => eval₂ (φ : A →+* K) w (w656176 P β s) / eval₂ (φ : A →+* K) w (P.h β)
variable (φ : A →ₐ[k] K) (w : Fin σ.N' → K)
theorem w373212 : (w687699 P β φ w).toRingHom.comp C = (φ : A →+* K) := RingHom.ext fun _ => aevalTower_C _ _ _
theorem w162929 (i : Fin σ.r) : ((w687699 P β φ w).toRingHom ∘ fun j => X (some (i, j))) = P.v749107 (φ : A →+* K) β w i := funext fun _ => aevalTower_X _ _ _
theorem w277091 (i : Fin σ.r) (f : v288669 σ.N A) : w687699 P β φ w (eval₂ C (fun j => X (some (i, j))) f) = eval₂ (φ : A →+* K) (P.v749107 (φ : A →+* K) β w i) f :=
  (eval₂_comp_left (w687699 P β φ w).toRingHom C (fun j => X (some (i, j))) f).trans (by rw [w373212, w162929])
theorem w362988 {c : ℕ} (G : Fin σ.r → Fin c → v288669 σ.N A) (κ : Fin σ.r → Fin c → Fin σ.N) (μ T : Fin σ.r → Fin (σ.n + 1) → Fin σ.N) :
    w687699 P β φ w (∏ i, v409239 (w364621 C (fun j => X (some (i, j))) (G i) (κ i) (μ i)) (T i)) = ∏ i, v409239 (w364621 (φ : A →+* K) (P.v749107 (φ : A →+* K) β w i) (G i) (κ i) (μ i)) (T i) :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => (w439131 (w687699 P β φ w).toRingHom C (fun j => X (some (i, j))) (G i) (κ i) (μ i) (T i)).trans (by rw [w373212, w162929]))
theorem w371417 (g : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A) (s : Fin σ.r → Fin σ.N) : w687699 P β φ w (X none * g * ∏ i, X (some (i, s i)) ^ (σ.n + 1)) =
    eval₂ (φ : A →+* K) w (P.u β) / eval₂ (φ : A →+* K) w (P.h β) * w687699 P β φ w g * ∏ i, P.v749107 (φ : A →+* K) β w i (s i) ^ (σ.n + 1) := by
  simp only [map_mul, map_prod, map_pow, w687699, aevalTower_X]
  rfl
end two
def v268372 : Prop := ∀ (k L A : Type) [Field k] [Field L] [CommRing A] [Algebra k L] [Algebra k ℂ] [Algebra k A] (σ : v088177) (P : w689945 σ A) β (j : A →ₐ[k] L) z (φ : A →ₐ[k] ℂ) w,
  (P.h β).IsHomogeneous σ.e → (∀ s, (w656176 P β s).IsHomogeneous σ.e) → eval₂ (j : A →+* L) z (P.h β) ≠ 0 → eval₂ (φ : A →+* ℂ) w (P.h β) ≠ 0 →
    (∀ f m, f.IsHomogeneous m → eval₂ (j : A →+* L) z f = 0 → eval₂ (φ : A →+* ℂ) w f = 0) → ∀ Q, w687699 P β j z Q = 0 → w687699 P β φ w Q = 0

theorem v537254 (fs : w291412) (w015032 : w752521) (w684590 : w712523) (w916319 : w826678) (cr : w199437) (w595371 : v268372) (dom : v441415) : w183804 := by
  classical
  intro k E L J _ _ _ _ _ _ _ _ _ n r m p w568087 τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z w628036 hp hp₂
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, w292459, hT⟩ := fs _ _ _ _ _ E _ G' hp.w002935
  obtain ⟨T', w168544, hT'⟩ := fs _ _ _ _ _ E _ G w628036.w002935
  refine ⟨T ∪ T', w292459.union w168544, fun A τ₁ y₁ G₁ w315772 P₁ P₃ _ w878625 _ hy hG hG' hP _ ⟨⟨G₀, e₀, f₀⟩, int⟩ => ?_⟩
  have w842588 : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have w942729 := (hT A _ w315772 w842588 (fun t ht => ⟨⟨t, w878625 (.inl ht)⟩, rfl⟩) hG').2.1
  obtain ⟨h1, -, e₁, γ, can⟩ := hT' A _ G₁ w842588 (fun t ht => ⟨⟨t, w878625 (.inr ht)⟩, rfl⟩) hG
  subst hP hG' e₀
  obtain ⟨j, hj⟩ : ∃ j : A →ₐ[k] L, (j : A →+* L) = (algebraMap E L).comp (A.val : A →+* E) := ⟨(IsScalarTower.toAlgHom k E L).comp A.val, rfl⟩
  have w626790 {M : ℕ} (w : Fin M → L) (f : v288669 M A) : eval₂ (algebraMap E L) w (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) w f := hj ▸ eval₂_map _ _ _ _
  have kill : ∀ u c, D (.inr u) ((j : A →+* L) c) = 0 := fun u c => hj ▸ (((w015032 k L).2.2 E).2 p τ δ hb.basis hb.dual (D (.inr u)) c).trans
    (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ((hg.dual (.inr u) (.inl a)).trans (ite_eq_right Sum.inr_ne_inl)))
  have p1 : ∀ (K : Type) [Field K] (φ : A →+* K) β w i, eval₂ φ w (P₁.h β) ≠ 0 → P₁.v749107 φ β w i (l β i) = 1 := fun K _ φ β w i u =>
    (congrArg (eval₂ φ w · / _) (map_injective _ w842588 ((hp.hom β).2.2 i).1)).trans (div_self u)
  have val : ∀ β, P₁.h β ≠ 0 → eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 ∧ (∀ i, P₁.v749107 (j : A →+* L) β z i = (x i (l β i))⁻¹ • x i) ∧ eval₂ (j : A →+* L) z (P₁.u β) / eval₂ (j : A →+* L) z (P₁.h β) *
      (Matrix.of fun u v : Fin r × Fin n => D (.inr u) (P₁.v749107 (j : A →+* L) β z v.1 (S β v.1 v.2))).det = ω := fun β u => by
    have := hp.val β fun v => u (map_injective _ w842588 (v.trans (map_zero _).symm))
    have e : (P₁.w910061 (A.val : A →+* E)).v749107 (algebraMap E L) β z = P₁.v749107 (j : A →+* L) β z := funext fun i => funext fun a => congrArg₂ _ (w626790 _ _) (w626790 _ _)
    rw [e] at this
    exact ⟨w626790 z _ ▸ this.1, this.2.1, (congrArg (· * _) (congrArg₂ _ (w626790 _ _) (w626790 _ _))).symm.trans this.2.2⟩
  have ker : ∀ β (φ : A →ₐ[k] ℂ) w, w662836 (gen w315772) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h β) ≠ 0 → ∀ Q, w687699 P₁ β j z Q = 0 → w687699 P₁ β φ w Q = 0 := fun β φ w g w579066 =>
    w595371 k L A _ P₁ β j z φ w (.of_map w842588 (hp.hom β).1) (by
      rintro (_ | s)
      exacts [.of_map w842588 (hp.hom β).2.1, .of_map w842588 (((hp.hom β).2.2 s.1).2 _)]) (val β fun u => w579066 (by rw [u, eval₂_zero])).1 w579066 fun f _ f1 w207706 =>
        w684590 _ _ A E _ _ w315772 f w842588 w942729 ((hp.w630204.2 _ _ (f1.map _)).2 ((w626790 z f).trans w207706)) ℂ φ w g
  have on : ∀ β, P₁.h β ≠ 0 → ∀ i a, eval₂ (j : A →+* L) (P₁.v749107 (j : A →+* L) β z i) (G₁ a) = 0 := fun β u i a => by
    rw [(val β u).2.1, v081207 _ (h1 a), ← w626790]
    exact mul_eq_zero_of_right _ ((w628036.on i).2 _ (Ideal.subset_span ⟨a, (congrFun hG a).symm⟩))
  have one : ∀ s : Fin q × (Fin r → Fin (n + 1) → Fin N) × (Fin r → Fin (N - (n + 1)) → J) × (Fin r → Fin (N - (n + 1)) → Fin N) × (Fin r → Fin N), ∃ (B : ℝ) (c : ℕ),
      ∀ (φ : A →ₐ[k] ℂ) w (R : ℝ), w662836 (gen w315772) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h s.1) ≠ 0 → 1 ≤ R → (∀ i, ‖φ (y₁ i)‖ ≤ R) →
        (∀ i, (Function.Injective (s.2.1 i) ∧ ∀ a, a ∉ range (s.2.2.2.1 i) ↔ a ∈ range (s.2.1 i)) ∧
          eval₂ (φ : A →+* ℂ) (P₁.v749107 (φ : A →+* ℂ) s.1 w i) (v015178 (G₁ ∘ s.2.2.1 i) id (s.2.2.2.1 i)) ≠ 0) → ∃ T : Fin r → Fin (n + 1) → Fin N,
        ‖eval₂ (φ : A →+* ℂ) w (P₁.u s.1) / eval₂ (φ : A →+* ℂ) w (P₁.h s.1) * (∏ i, v409239 (w364621 (φ : A →+* ℂ) (P₁.v749107 (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i))
          (Fin.cons (l s.1 i) (S s.1 i))) * ∏ i, P₁.v749107 (φ : A →+* ℂ) s.1 w i (s.2.2.2.2 i) ^ (n + 1)‖ ≤
            B * R ^ c * ‖∏ i, v409239 (w364621 (φ : A →+* ℂ) (P₁.v749107 (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i)) (T i)‖ := by
    rintro ⟨β, μ, ι, κ, s⟩
    by_cases w113447 : P₁.h β ≠ 0 ∧ ∀ i, (Function.Injective (μ i) ∧ ∀ a, a ∉ range (κ i) ↔ a ∈ range (μ i)) ∧ eval₂ (j : A →+* L) (P₁.v749107 (j : A →+* L) β z i) (v015178 (G₁ ∘ ι i) id (κ i)) ≠ 0
    swap
    · exact ⟨0, 0, fun φ w R g w579066 _ _ h => (w113447 ⟨fun u => w579066 (by rw [u, eval₂_zero]), fun i => ⟨(h i).1, fun u => (h i).2
        ((w277091 P₁ β φ w i _).symm.trans (ker β φ w g w579066 _ ((w277091 P₁ β j z i _).trans u)))⟩⟩).elim⟩
    obtain ⟨h0, w113447⟩ := w113447
    obtain ⟨v1, v2, v3⟩ := val β h0
    obtain ⟨B, c, hB⟩ := w979008 dom (w687699 P₁ β j z) (fun i => C (y₁ i)) (X none * (∏ i, v409239 (w364621 C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (Fin.cons (l β i) (S β i))) *
      ∏ i, X (some (i, s i)) ^ (n + 1)) (fun T : Fin r → Fin (n + 1) → Fin N => ∏ i, v409239 (w364621 C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (T i)) fun O w244205 yo => by
        have w030822 : ∀ i, algebraMap E L (y i) ∈ O := fun i => hy i ▸ (RingHom.congr_fun ((w373212 P₁ β j z).trans hj) (y₁ i)) ▸ yo i
        have t0 : ∀ i, (x i (l β i))⁻¹ ≠ 0 := fun i u => one_ne_zero ((p1 L _ β z i v1).symm.trans (by rw [v2, u, zero_smul, Pi.zero_apply]))
        obtain ⟨T, hT⟩ := w479701 w916319 w628036 f₀ (fun a => Algebra.adjoin_induction (s := range y) (p := fun a _ => algebraMap E L a ∈ O) (fun _ ⟨i, e⟩ => e ▸ w030822 i)
          (fun c => IsScalarTower.algebraMap_apply k E L c ▸ w244205 c) (fun _ _ _ _ a b => map_add (algebraMap E L) _ _ ▸ add_mem a b)
          (fun _ _ _ _ a b => map_mul (algebraMap E L) _ _ ▸ mul_mem a b) (hr.gen.le a.2)) (int O w244205 w030822) t0 s
        simp only [← v2] at hT
        refine ⟨T, ?_⟩
        rw [(w371417 P₁ β j z _ s).trans (congrArg (_ * · * _) (w362988 P₁ β j z _ κ μ _)), w362988 P₁ β j z _ κ μ T]
        have w794211 := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
          w044709 cr _ _ _ (w113447 i).1.1 (w113447 i).1.2 (w113447 i).2 _ (fun a b => v833398 (fun a => D (.inr (i, a))) _ (fun a => kill _) _ (h1 _) (on β h0 i (ι i b)) a) (T i))).trans Finset.prod_mul_distrib
        rw [w683382 _ fun u v w => by rw [v2, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, Derivation.leibniz_div, w628036.w683382 u _ _ w, w628036.w683382 u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero],
          Finset.prod_congr rfl fun i _ => ((w479638 (fun a => D (.inr (i, a))) _ ((p1 L _ β z i v1).trans_ne one_ne_zero) (S β i)).trans (by
            simp only [p1 L _ β z i v1, one_pow, one_mul, div_one])).symm] at v3
        have w456038 := w794211 fun i => Fin.cons (l β i) (S β i)
        have w310890 := left_ne_zero_of_mul (w456038 ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero (n + 1) (w113447 i).2) (right_ne_zero_of_mul (v3 ▸ hg.ne)))
        refine le_of_mul_le_mul_left ?_ ((O.valuation.pos_iff).2 w310890)
        rw [← map_mul, ← map_mul, ← w794211 T, ← mul_assoc, mul_left_comm, ← w456038, mul_left_comm, v3, mul_assoc, map_mul, map_mul O.valuation (∏ i, _ ^ (n + 1))]
        exact mul_le_mul' le_rfl hT
    refine ⟨B, c, fun φ w R g w579066 w588463 hR _ => (hB (w687699 P₁ β φ w) R (ker β φ w g w579066) w588463 fun i => (congrArg norm (RingHom.congr_fun (w373212 P₁ β φ w) (y₁ i))).trans_le (hR i)).imp fun T h => ?_⟩
    rwa [(w371417 P₁ β φ w _ s).trans (congrArg (_ * · * _) (w362988 P₁ β φ w _ κ μ _)), w362988 P₁ β φ w _ κ μ T] at h
  choose B c hB using one
  obtain ⟨B', c', hu⟩ := w405995 B c
  refine ⟨B', c', fun φ R w588463 hR w g β w579066 v w573381 => ?_⟩
  have z0 : ∀ i a, eval₂ (φ : A →+* ℂ) (P₁.v749107 (φ : A →+* ℂ) β w i) (G₁ a) = 0 := fun i a =>
    (w277091 P₁ β φ w i _).symm.trans (ker β φ w g w579066 _ ((w277091 P₁ β j z i _).trans (on β (fun u => w579066 (by rw [u, eval₂_zero])) i a)))
  have n0 : ∀ i, P₁.v749107 (φ : A →+* ℂ) β w i ≠ 0 := fun i u => one_ne_zero ((p1 ℂ _ β w i w579066).symm.trans (congrFun u _))
  choose S₀ ι κ _ u cp using fun i => w916319 N n 0 0 e₁ d A ℂ J (φ : A →+* ℂ) G₁ γ (l β i) _ h1 can (p1 ℂ _ β w i w579066) (z0 i)
  have le : Fin r → n + 1 ≤ N := fun i => by
    obtain ⟨b, -, li, -⟩ := can.2 ℂ (φ : A →+* ℂ) _ (n0 i) (Ideal.span_le.2 (range_subset_iff.2 (z0 i)) : gen G₁ ≤ RingHom.ker (eval₂Hom _ _))
    simpa using li.fintype_card_le_finrank
  choose s hs using fun i => @Finite.exists_max _ _ _ ⟨l β i⟩ _ fun a => ‖P₁.v749107 (φ : A →+* ℂ) β w i a‖
  obtain ⟨T, h⟩ := hB ⟨β, fun i => Fin.cons (l β i) (S₀ i), ι, κ, s⟩ φ w R g w579066 w588463 hR fun i => ⟨inj (le i) (cp i), (u i).ne_zero⟩
  have w794211 := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
    w044709 cr _ _ (G₁ ∘ ι i) (inj (le i) (cp i)).1 (inj (le i) (cp i)).2 (u i).ne_zero (v i) (fun a b => (w573381 i).1 a _ (Ideal.subset_span ⟨_, rfl⟩)) (T i))).trans Finset.prod_mul_distrib
  refine fin (t := ∏ i, ‖P₁.v749107 (φ : A →+* ℂ) β w i‖ ^ (n + 1)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (u i).ne_zero) (w794211 fun i => Fin.cons (l β i) (S β i)) (w794211 T)
    ((norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (w573381 i).2 (T i))) (Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (n0 i)) _) (hu R w588463).1
    (le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_mul _ _).symm) (h.trans (mul_le_mul_of_nonneg_right ((hu R w588463).2 _) (norm_nonneg _))))
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hs i)) _).trans_eq (norm_pow _ _).symm

end w675311.B.w406518
