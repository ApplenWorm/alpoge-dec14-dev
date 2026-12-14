module
public import P.M48907

@[expose] public section

noncomputable section
namespace w439130.V.w564828.w772755
open Module w351061 Filter w439130.V.w564828.v786994 w439130.V.w564828.v131027

namespace Order

def w723585 {𝒮 : w192698} (X : w156643 𝒮) {r n k m : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K)
    (y : (Fin n → Fin k) → 𝒮.𝔸.L) (a : Fin m → Fin r) : 𝒮.𝔸.L :=
  ∑ b, y b * X.ι (v333374 (v ∘ a) (v440608 t b))

def w720056 {K : Type} [Field K] {n : ℕ} (t : Fin n → K) (k : ℕ) (T : Finset (Fin n)) : K :=
  ∏ j, if j ∈ T then t j ^ k else 1

def w386598 {K : Type} [Field K] {n : ℕ} (t : Fin n → K) (k : ℕ) (T : Finset (Fin n)) (b : Fin n → Fin k) :
    K :=
  ∏ j, if j ∈ T then (t j)⁻¹ ^ (k - b j) else t j ^ (b j : ℕ)

def v734643 (x : ℚ) : ℝ := ∑ᶠ w, Real.log (max 1 (w440787 w x))

theorem w692418 {K : Type} [Field K] {n k : ℕ} (t : Fin n → K) (ht : ∀ j, t j ≠ 0) (T : Finset (Fin n))
    (b : Fin n → Fin k) : v440608 t b = w720056 t k T * w386598 t k T b := by
  unfold v440608 w720056 w386598
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · have hb : (b j : ℕ) ≤ k := (b j).isLt.le
    rw [← pow_sub_mul_pow (t j) hb, inv_pow, mul_comm (t j ^ (k - (b j : ℕ))), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (ht j)), mul_one]
  · rw [one_mul]

theorem w747325 {K : Type} [Field K] {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) : w720056 t k T ≠ 0 := by
  unfold w720056
  rw [Finset.prod_ne_zero_iff]
  intro j _
  split_ifs
  · exact pow_ne_zero _ (ht j)
  · exact one_ne_zero

theorem w290370 {𝒮 : w192698} (X : w156643 𝒮) {r n k m : ℕ} (t : Fin n → X.K)
    (v : Fin r → Derivation ℚ X.K X.K) (y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (w800715 : ∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (v333374 (v ∘ a) (v440608 t b)) = 0)
    {φ : X.K →ₗ[ℚ] X.K} (hφ : φ ∈ w034233 v m) : ∑ b, y b * X.ι (φ (v440608 t b)) = 0 := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    exact w800715 j hj a
  | zero => simp
  | add x x' _ _ hx hx' =>
    simp only [LinearMap.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hx', add_zero]
  | smul c x _ hx =>
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul]
    calc ∑ b, y b * (X.ι c * X.ι (x (v440608 t b))) = X.ι c * ∑ b, y b * X.ι (x (v440608 t b)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [hx, mul_zero]

theorem w055141 {L : Type} [CommRing L] {r m : ℕ} (A B : Matrix (Fin r) (Fin r) L)
    (F : (Fin m → Fin r) → L) (I : Fin m → Fin r) :
    ∑ a : Fin m → Fin r, (∏ j, (A * B) (I j) (a j)) * F a =
      ∑ κ : Fin m → Fin r, (∏ j, A (I j) (κ j)) * ∑ a : Fin m → Fin r, (∏ j, B (κ j) (a j)) * F a := by
  simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun a _ => by ring

theorem w305669 {L : Type} [Field L] {r m : ℕ} (e : Matrix (Fin r) (Fin r) L) (he : e.det ≠ 0)
    (F : (Fin m → Fin r) → L) (hF : ∃ a, F a ≠ 0) :
    ∃ I : Fin m → Fin r, ∑ a, (∏ j, e (I j) (a j)) * F a ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a₀, ha₀⟩ := hF
  apply ha₀
  have key := w055141 e⁻¹ e F a₀
  rw [Matrix.nonsing_inv_mul e (isUnit_iff_ne_zero.2 he)] at key
  have w313712 : ∑ a, (∏ j, (1 : Matrix (Fin r) (Fin r) L) (a₀ j) (a j)) * F a = F a₀ := by
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hb
      obtain ⟨j, hj⟩ : ∃ j, a₀ j ≠ b j := by
        by_contra hc
        push Not at hc
        exact hb (funext hc).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    · simp
  rw [← w313712, key]
  simp [h]

theorem w378740 (leading : w997846) {𝒮 : w192698} (X : w156643 𝒮) {r n k m : ℕ} (t : Fin n → X.K)
    (ht : ∀ j, t j ≠ 0) (v : Fin r → Derivation ℚ X.K X.K) (y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (w800715 : ∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (v333374 (v ∘ a) (v440608 t b)) = 0)
    (C : Matrix (Fin r) (Fin r) X.K) (T : Finset (Fin n)) (κ : Fin m → Fin r) :
    ∑ a : Fin m → Fin r, (∏ j, C.map X.ι (κ j) (a j)) * w723585 X v t y a =
      X.ι (w720056 t k T) *
        ∑ b, y b * X.ι (v333374 (fun j => ∑ a, C (κ j) a • v a) (w386598 t k T b)) := by
  set g := w720056 t k T with hg
  have hg0 : g ≠ 0 := w747325 t ht k T
  set lead : X.K →ₗ[ℚ] X.K := ∑ a : Fin m → Fin r, (∏ j, C (κ j) (a j)) • (v333374 (v ∘ a) : X.K →ₗ[ℚ] X.K)
    with hlead
  have w586911 : ∑ a : Fin m → Fin r, (∏ j, C.map X.ι (κ j) (a j)) * w723585 X v t y a =
      ∑ b, y b * X.ι (lead (v440608 t b)) := by
    simp only [w723585, Matrix.map_apply, hlead, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, map_sum, map_mul, map_prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hmem := leading X.K r m v (fun j a => C (κ j) a) g⁻¹
  set φ := (v333374 fun j => ∑ a, C (κ j) a • v a) ∘ₗ LinearMap.mulLeft ℚ g⁻¹ -
    g⁻¹ • ∑ a : Fin m → Fin r, (∏ j, C (κ j) (a j)) • (v333374 (v ∘ a) : X.K →ₗ[ℚ] X.K) with hφ
  have w651658 : ∀ b, lead (v440608 t b) =
      g * ((v333374 fun j => ∑ a, C (κ j) a • v a) (w386598 t k T b) - φ (v440608 t b)) := by
    intro b
    have hp := w692418 t ht T b
    rw [hφ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      smul_eq_mul, ← hlead, hp, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul, ← hp]
    field_simp
    ring
  have w579418 := w290370 X t v y w800715 hmem
  rw [w586911]
  simp only [w651658, map_mul, map_sub]
  calc ∑ b, y b * (X.ι g * (X.ι ((v333374 fun j => ∑ a, C (κ j) a • v a) (w386598 t k T b)) -
        X.ι (φ (v440608 t b))))
      = X.ι g * (∑ b, y b * X.ι ((v333374 fun j => ∑ a, C (κ j) a • v a) (w386598 t k T b)) -
          ∑ b, y b * X.ι (φ (v440608 t b))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by rw [w579418, sub_zero]

theorem w964759 (leading : w997846) {𝒮 : w192698} (X : w156643 𝒮) {r n k m : ℕ}
    (t : Fin n → X.K) (ht : ∀ j, t j ≠ 0) (v : Fin r → Derivation ℚ X.K X.K) (y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (w800715 : ∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (v333374 (v ∘ a) (v440608 t b)) = 0)
    (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (f : Fin r → X.K) (C : Matrix (Fin r) (Fin r) X.K)
    (hC : C * Matrix.of (fun a q => v a (f q) / f q) = 1) (T : Finset (Fin n)) (I : Fin m → Fin r) :
    ∑ a, (∏ j, e (I j) (a j)) * w723585 X v t y a =
      ∑ κ : Fin m → Fin r, (∏ j, Matrix.mulVec e (X.w628129 v (f (κ j))) (I j)) *
        (X.ι (w720056 t k T) *
          ∑ b, y b * X.ι (v333374 (fun j => ∑ a, C (κ j) a • v a) (w386598 t k T b))) := by
  set M : Matrix (Fin r) (Fin r) X.K := Matrix.of (fun a q => v a (f q) / f q) with hM
  have w006444 : M * C = 1 := mul_eq_one_comm.1 hC
  set s : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := e * M.map X.ι with hs
  have hs' : ∀ I' q, s I' q = Matrix.mulVec e (X.w628129 v (f q)) I' := by
    intro I' q
    simp [hs, hM, Matrix.mul_apply, Matrix.mulVec, dotProduct, w156643.w628129]
  have he : e = s * C.map X.ι := by
    rw [hs, Matrix.mul_assoc, ← Matrix.map_mul, w006444, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  calc ∑ a, (∏ j, e (I j) (a j)) * w723585 X v t y a
      = ∑ a, (∏ j, (s * C.map X.ι) (I j) (a j)) * w723585 X v t y a := by rw [← he]
    _ = _ := by
      rw [w055141]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [w378740 leading X t ht v y w800715 C T κ]
      simp only [hs']

theorem w702136 {𝒮 : w192698}
    (w724196 : ∀ (τ : Type) (u : τ → 𝒮.𝔸.L) (F : MvPolynomial τ ℤ), ∀ᶠ i in (𝒮.U : Filter ℕ),
      𝒮.𝔸.val i (MvPolynomial.aeval u F) = MvPolynomial.aeval (fun q => 𝒮.𝔸.val i (u q)) F)
    {m r n k : ℕ} (P : (Fin m → Fin r) → Fin m → 𝒮.𝔸.L) (G : 𝒮.𝔸.L) (Y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (W : (Fin m → Fin r) → (Fin n → Fin k) → 𝒮.𝔸.L) :
    ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i (∑ κ, (∏ j, P κ j) * (G * ∑ b, Y b * W κ b)) =
      ∑ κ, (∏ j, 𝒮.𝔸.val i (P κ j)) * (𝒮.𝔸.val i G * ∑ b, 𝒮.𝔸.val i (Y b) * 𝒮.𝔸.val i (W κ b)) := by
  let u : ((Fin m → Fin r) × Fin m) ⊕ (Unit ⊕ ((Fin n → Fin k) ⊕ ((Fin m → Fin r) × (Fin n → Fin k)))) →
      𝒮.𝔸.L := Sum.elim (fun p => P p.1 p.2) (Sum.elim (fun _ => G) (Sum.elim Y fun p => W p.1 p.2))
  let F : MvPolynomial (((Fin m → Fin r) × Fin m) ⊕ (Unit ⊕ ((Fin n → Fin k) ⊕ ((Fin m → Fin r) × (Fin n → Fin k)))))
      ℤ := ∑ κ : Fin m → Fin r, (∏ j, MvPolynomial.X (Sum.inl (κ, j))) *
        (MvPolynomial.X (Sum.inr (Sum.inl ())) * ∑ b : Fin n → Fin k, MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl b))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (κ, b)))))
  have h1 : MvPolynomial.aeval u F = ∑ κ, (∏ j, P κ j) * (G * ∑ b, Y b * W κ b) := by
    simp [F, u, map_sum, map_prod, map_mul]
  filter_upwards [w724196 _ u F] with i hi
  rw [← h1, hi]
  simp [F, u, map_sum, map_prod, map_mul]

theorem w718920 {𝒮 : w192698}
    (w724196 : ∀ (τ : Type) (u : τ → 𝒮.𝔸.L) (F : MvPolynomial τ ℤ), ∀ᶠ i in (𝒮.U : Filter ℕ),
      𝒮.𝔸.val i (MvPolynomial.aeval u F) = MvPolynomial.aeval (fun q => 𝒮.𝔸.val i (u q)) F)
    {n : ℕ} (A B : Fin n → 𝒮.𝔸.L) (T : Finset (Fin n)) (p q : Fin n → ℕ) :
    ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i (∏ j, if j ∈ T then A j ^ p j else B j ^ q j) =
      ∏ j, if j ∈ T then 𝒮.𝔸.val i (A j) ^ p j else 𝒮.𝔸.val i (B j) ^ q j := by
  let u : Fin n ⊕ Fin n → 𝒮.𝔸.L := Sum.elim A B
  let F : MvPolynomial (Fin n ⊕ Fin n) ℤ :=
    ∏ j, if j ∈ T then MvPolynomial.X (Sum.inl j) ^ p j else MvPolynomial.X (Sum.inr j) ^ q j
  have h1 : ∀ (R : Type) [CommRing R] (u' : Fin n ⊕ Fin n → R), MvPolynomial.aeval u' F =
      ∏ j, if j ∈ T then u' (Sum.inl j) ^ p j else u' (Sum.inr j) ^ q j := by
    intro R _ u'
    simp only [F, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  filter_upwards [w724196 _ u F] with i hi
  have e1 := h1 _ u
  have e2 := h1 _ fun q => 𝒮.𝔸.val i (u q)
  simp only [u, Sum.elim_inl, Sum.elim_inr] at e1 e2
  rw [← e1, hi, e2]

theorem w181134 (w : AbsoluteValue ℚ ℝ) (a b : ℝ) : w542240 w a * w542240 w b = w542240 w (a * b) := by
  unfold w542240
  split_ifs <;> simp

theorem w587092 (w : AbsoluteValue ℚ ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ w542240 w a := by
  unfold w542240
  split_ifs <;> linarith

theorem w179724 {σ : Type} (w : AbsoluteValue ℚ ℝ) (s : Finset σ) (g : σ → ℚ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x ∈ s, w (g x) ≤ B) : w (∑ x ∈ s, g x) ≤ w542240 w s.card * B := by
  classical
  unfold w542240
  split_ifs with hna
  · rw [one_mul]
    induction s using Finset.induction_on with
    | empty => simp [hB]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx)))
  · calc w (∑ x ∈ s, g x) ≤ ∑ x ∈ s, w (g x) := w.sum_le s g
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

theorem w061621 (w : AbsoluteValue ℚ ℝ) {m r n k : ℕ} (P : (Fin m → Fin r) → Fin m → ℚ) (G : ℚ)
    (Y : (Fin n → Fin k) → ℚ) (W : (Fin m → Fin r) → (Fin n → Fin k) → ℚ) (β γ Q : ℝ) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hQ : 0 ≤ Q) (hP : ∀ κ j, w (P κ j) ≤ β) (hY : ∀ b, w (Y b) ≤ γ)
    (hW : ∀ κ b, w (W κ b) ≤ Q) :
    w (∑ κ, (∏ j, P κ j) * (G * ∑ b, Y b * W κ b)) ≤
      w542240 w ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) * (β ^ m * γ) * (w G * Q) := by
  have inner : ∀ κ, w ((∏ j, P κ j) * (G * ∑ b, Y b * W κ b)) ≤
      β ^ m * (w G * (w542240 w (Fintype.card (Fin n → Fin k)) * (γ * Q))) := by
    intro κ
    rw [map_mul, map_mul, map_prod]
    have h1 : ∏ j, w (P κ j) ≤ β ^ m := by
      calc ∏ j, w (P κ j) ≤ ∏ _j : Fin m, β :=
            Finset.prod_le_prod₀ (fun j _ => w.nonneg _) fun j _ => hP κ j
        _ = β ^ m := by simp
    have h2 : w (∑ b, Y b * W κ b) ≤ w542240 w (Fintype.card (Fin n → Fin k)) * (γ * Q) := by
      have := w179724 w Finset.univ (fun b => Y b * W κ b) (γ * Q) (mul_nonneg hγ hQ)
        fun b _ => by rw [map_mul]; exact mul_le_mul (hY b) (hW κ b) (w.nonneg _) hγ
      rw [Finset.card_univ] at this
      exact this
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (w.nonneg _))
      (mul_nonneg (w.nonneg _) (w.nonneg _)) (pow_nonneg hβ _)
  have := w179724 w Finset.univ _ _ (mul_nonneg (pow_nonneg hβ m) (mul_nonneg (w.nonneg G)
    (mul_nonneg (w587092 w (Nat.cast_nonneg _)) (mul_nonneg hγ hQ)))) fun κ _ => inner κ
  rw [Finset.card_univ] at this
  calc _ ≤ _ := this
    _ = _ := by rw [← w181134]; ring

theorem w094753 (𝒮 : w192698) (lam : ℝ) (m k i : ℕ) (w : Option Nat.Primes) :
    bound 𝒮 lam i w ^ m * bound 𝒮 (-(k : ℝ)) i w = bound 𝒮 (m * lam - k) i w ^ 1 := by
  cases w with
  | none =>
    simp only [bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [bound]

theorem w385970 (w683356 : w110534) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (w440787 w x))).Finite ∧ 0 ≤ v734643 x ∧
      v734643 x ≤ 2 * ht x := by
  obtain ⟨w107972, -, w728137⟩ := w683356
  obtain ⟨hfin, -, hle⟩ := w728137 x hx
  have hpos : ∀ w, 0 < w440787 w x := fun w => by rw [← w107972]; exact (v485645 w).pos hx
  have hsub : (Function.support fun w => Real.log (max 1 (w440787 w x))) ⊆
      Function.support fun w => Real.log (w440787 w x) := by
    intro w hw h0
    apply hw
    rcases Real.log_eq_zero.1 h0 with h | h | h
    · exact absurd h (hpos w).ne'
    · simp only [h, max_self, Real.log_one]
    · linarith [hpos w]
  have w539228 := hfin.subset hsub
  refine ⟨w539228, finsum_nonneg fun w => Real.log_nonneg (le_max_left _ _), le_trans ?_ hle⟩
  have h1 : (Function.support fun w => Real.log (max 1 (w440787 w x))) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]; exact hsub
  have h2 : (Function.support fun w => |Real.log (w440787 w x)|) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
    intro w hw
    simpa [Function.mem_support] using hw
  unfold v734643
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun w _ => ?_
  rcases le_total (w440787 w x) 1 with h | h
  · rw [max_eq_left h, Real.log_one]; exact abs_nonneg _
  · rw [max_eq_right h]; exact le_abs_self _

theorem w576267 (w683356 : w110534) (𝒮 : w192698) {x : 𝒮.𝔸.L}
    (hx : ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i x ≠ 0) :
    ∃ h : ℝ, Tendsto (fun i => v734643 (𝒮.𝔸.val i x) / 𝒮.J i) 𝒮.U (nhds h) := by
  obtain ⟨C, hC⟩ := 𝒮.𝔸.bounded x
  have w513829 : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have hmem : ∀ᶠ i in (𝒮.U : Filter ℕ), v734643 (𝒮.𝔸.val i x) / 𝒮.J i ∈ Set.Icc 0 (2 * C) := by
    filter_upwards [hx, hC, w513829] with i hi w690237 hJi
    obtain ⟨-, h0, h1⟩ := w385970 w683356 hi
    exact ⟨div_nonneg h0 hJi.le, (div_le_iff₀ hJi).2 (by linarith)⟩
  obtain ⟨h, -, hh⟩ := isCompact_Icc.ultrafilter_le_nhds
    (𝒮.U.map fun i => v734643 (𝒮.𝔸.val i x) / 𝒮.J i)
    (by rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]; exact hmem)
  exact ⟨h, by rwa [Ultrafilter.coe_map] at hh⟩

theorem w720039 {α : Type} {n : ℕ} (F : α → ℝ) (G : Fin n → α → ℝ) (p q : ℝ)
    (hF : (Function.support F).Finite) (hG : ∀ j, (Function.support (G j)).Finite) :
    (Function.support fun a => p * F a + q * ∑ j, G j a).Finite ∧
      ∑ᶠ a, (p * F a + q * ∑ j, G j a) = p * ∑ᶠ a, F a + q * ∑ j, ∑ᶠ a, G j a := by
  classical
  let P : Finset α := hF.toFinset ∪ Finset.univ.biUnion fun j => (hG j).toFinset
  have w190408 : Function.support F ⊆ P := fun a ha => by
    simp only [P, Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]; exact Or.inl ha
  have w282145 : ∀ j, Function.support (G j) ⊆ P := fun j a ha => by
    simp only [P, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Set.Finite.mem_toFinset]
    exact Or.inr ⟨j, ha⟩
  have w767865 : (Function.support fun a => p * F a + q * ∑ j, G j a) ⊆ P := by
    intro a ha
    by_contra hn
    apply ha
    have h1 : F a = 0 := by by_contra h; exact hn (w190408 h)
    have h2 : ∀ j, G j a = 0 := fun j => by by_contra h; exact hn (w282145 j h)
    simp [h1, h2]
  refine ⟨P.finite_toSet.subset w767865, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ w767865, finsum_eq_sum_of_support_subset _ w190408]
  rw [Finset.sum_congr rfl fun j _ => finsum_eq_sum_of_support_subset _ (w282145 j)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

theorem w389382 (𝒮 : w192698) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

end Order

open w439130.V.w564828.w772755.Order in
theorem w940557 : w393100 := by
  intro values w683356 w412403 w743221 leading stationary w045661 𝒮 X n t ht
  classical
  obtain ⟨-, -, w660710, w879684, -, -, w534102, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  have w225198 : ∀ w x, v485645 w x = w440787 w x := w683356.1
  have htne : ∀ j, ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i (X.ι (t j)) ≠ 0 :=
    fun j => w879684 _ ((map_ne_zero X.ι).2 (ht j))
  choose h hh using fun j => w576267 w683356 𝒮 (htne j)
  refine ⟨1 + ∑ j, h j, ?_⟩
  intro Φ r k m v lam y hΦ w559697 w968821 hy w800715 w713276
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : (0 : ℝ) < ε / 2 ^ m := by positivity
  obtain ⟨Φ₁, hΦ₁, hsub, w860526⟩ := stationary 𝒮 X Φ r v (-lam) hΦ w559697 w968821 _ hη
  obtain ⟨e, he, w800729⟩ := w968821 Φ₁ hΦ₁ hsub
  obtain ⟨I, hI⟩ := w305669 e he (w723585 X v t y) w713276
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => w386598 t k p.1 p.2
  obtain ⟨Φ', c, w763155, w117265, w937357⟩ := w045661 𝒮 X Φ₁ S r m v hΦ₁ w559697
  obtain ⟨hv₁, w432129⟩ := w412403 𝒮 X Φ₁ (Fin r) v r v hΦ₁ w559697 w559697 rfl
  obtain ⟨hv', w537308⟩ := w412403 𝒮 X Φ' (Fin r) v r v w763155 w559697 w559697 rfl
  have hE := Filter.eventually_all.2 fun a => (w800729 a : _)
  have hT := Filter.eventually_all.2 htne
  have hinv : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ j,
      𝒮.𝔸.val i (X.ι ((t j)⁻¹)) = (𝒮.𝔸.val i (X.ι (t j)))⁻¹ :=
    Filter.eventually_all.2 fun j => by simpa only [map_inv₀] using w660710 (X.ι (t j))
  have hx : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ p : Finset (Fin n) × (Fin n → Fin k),
      𝒮.𝔸.val i (X.ι (w386598 t k p.1 p.2)) = ∏ j, if j ∈ p.1 then
        𝒮.𝔸.val i (X.ι ((t j)⁻¹)) ^ (k - (p.2 j : ℕ)) else 𝒮.𝔸.val i (X.ι (t j)) ^ (p.2 j : ℕ) :=
    Filter.eventually_all.2 fun p => by
      have e1 : X.ι (w386598 t k p.1 p.2) = ∏ j, if j ∈ p.1 then X.ι ((t j)⁻¹) ^ (k - (p.2 j : ℕ))
          else X.ι (t j) ^ (p.2 j : ℕ) := by
        simp only [w386598, map_prod]
        exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [map_pow]
      rw [e1]
      exact w718920 w534102 (fun j => X.ι ((t j)⁻¹)) (fun j => X.ι (t j)) p.1
        (fun j => k - (p.2 j : ℕ)) fun j => p.2 j
  have hg : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ T : Finset (Fin n),
      𝒮.𝔸.val i (X.ι (w720056 t k T)) =
        ∏ j, if j ∈ T then 𝒮.𝔸.val i (X.ι (t j)) ^ k else 𝒮.𝔸.val i (X.ι 1) ^ 0 :=
    Filter.eventually_all.2 fun T => by
      have e1 : X.ι (w720056 t k T) = ∏ j, if j ∈ T then X.ι (t j) ^ k else X.ι 1 ^ 0 := by
        simp only [w720056, map_prod]
        exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [map_pow]
      rw [e1]
      exact w718920 w534102 (fun j => X.ι (t j)) (fun _ => X.ι 1) T (fun _ => k) fun _ => 0
  have hz : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ p : (Fin r → Φ₁) × Finset (Fin n),
      𝒮.𝔸.val i (∑ κ : Fin m → Fin r, (∏ j, Matrix.mulVec e (X.w628129 v (p.1 (κ j) : X.K)) (I j)) *
        (X.ι (w720056 t k p.2) * ∑ b, y b * X.ι (v333374 (fun j => ∑ a, c (fun q => (p.1 q : X.K)) (κ j) a • v a)
          (w386598 t k p.2 b)))) =
      ∑ κ : Fin m → Fin r, (∏ j, 𝒮.𝔸.val i (Matrix.mulVec e (X.w628129 v (p.1 (κ j) : X.K)) (I j))) *
        (𝒮.𝔸.val i (X.ι (w720056 t k p.2)) * ∑ b, 𝒮.𝔸.val i (y b) * 𝒮.𝔸.val i
          (X.ι (v333374 (fun j => ∑ a, c (fun q => (p.1 q : X.K)) (κ j) a • v a) (w386598 t k p.2 b)))) :=
    Filter.eventually_all.2 fun p => w702136 w534102
      (fun κ j => Matrix.mulVec e (X.w628129 v (p.1 (κ j) : X.K)) (I j)) (X.ι (w720056 t k p.2)) y
      fun κ b => X.ι (v333374 (fun j => ∑ a, c (fun q => (p.1 q : X.K)) (κ j) a • v a) (w386598 t k p.2 b))
  let a : ℕ → Option Nat.Primes → ℝ := fun i w => v542752 (v485645 w) (w581994 X Φ₁ (w380655 X v) i w) ^ 2 ^ m
  let a' : ℕ → Option Nat.Primes → ℝ := fun i w => v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) ^ 2 ^ m *
    ∏ j, max 1 (w440787 w (𝒮.𝔸.val i (X.ι (t j)))) ^ k
  let N : ℝ := (Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)
  have hM : ∀ i w, 0 < ∏ j, max 1 (w440787 w (𝒮.𝔸.val i (X.ι (t j)))) ^ k :=
    fun i w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have w990265 : ∀ i, (∀ w, 0 < v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w)) →
      (fun w => Real.log (a' i w)) = fun w => ((2 ^ m : ℕ) : ℝ) *
        Real.log (v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w)) +
          (k : ℝ) * ∑ j, Real.log (max 1 (w440787 w (𝒮.𝔸.val i (X.ι (t j))))) := by
    intro i hpos
    funext w
    simp only [a']
    rw [Real.log_mul (pow_ne_zero _ (hpos w).ne') (hM i w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  have hloc : ∀ᶠ i in (𝒮.U : Filter ℕ), (Function.support fun w => Real.log (a i w)).Finite ∧
      (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
        w440787 w (𝒮.𝔸.val i (∑ α, (∏ j, e (I j) (α j)) * w723585 X v t y α)) * a i w ≤
          w542240 (v485645 w) N * bound 𝒮 ((m : ℝ) * lam - k) i w ^ 1 * a' i w := by
    filter_upwards [hE, w937357, hy, hv₁, hv', hT, hinv, hx, hg, hz] with i hE w937357 hy hv₁ hv' hT hinv hx hg hz
    refine ⟨?_, ?_, fun w => ?_⟩
    · refine hv₁.2.subset fun w hw => ?_
      simp only [a, Function.mem_support, Real.log_pow] at hw ⊢
      exact fun h0 => hw (by rw [h0, mul_zero])
    · rw [w990265 i hv'.1]
      exact (w720039 _ _ _ _ hv'.2 fun j => (w385970 w683356 (hT j)).1).1
    obtain ⟨f, hf, hcf, hW⟩ := w937357 w
    have hV₁ := hv₁.1 w
    have hV' := hv'.1 w
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM i w), ?_⟩
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < w440787 w (𝒮.𝔸.val i (X.ι (t j)))
    have w467158 : ∀ j, j ∈ T ↔ 1 < w440787 w (𝒮.𝔸.val i (X.ι (t j))) := fun j => by simp [T]
    have w505696 : ∀ x, 0 ≤ w440787 w x := fun x => by rw [← w225198]; exact (v485645 w).nonneg _
    have w984379 : ∀ b : Fin n → Fin k, w440787 w (𝒮.𝔸.val i (X.ι (w386598 t k T b))) ≤ 1 := by
      intro b
      rw [hx (T, b), ← w225198, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (v485645 w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, hinv j, map_inv₀, w225198]
        have h1 := (w467158 j).1 hj
        exact pow_le_one₀ (inv_nonneg.2 (w505696 _)) (inv_le_one_of_one_le₀ h1.le)
      · rw [map_pow, w225198]
        exact pow_le_one₀ (w505696 _) (not_lt.1 fun h1 => hj ((w467158 j).2 h1))
    have hG : v485645 w (𝒮.𝔸.val i (X.ι (w720056 t k T))) =
        ∏ j, max 1 (w440787 w (𝒮.𝔸.val i (X.ι (t j)))) ^ k := by
      rw [hg T, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, w225198, max_eq_right ((w467158 j).1 hj).le]
      · rw [pow_zero, map_one, max_eq_left (not_lt.1 fun h1 => hj ((w467158 j).2 h1)), one_pow]
    have w571209 : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        v485645 w (𝒮.𝔸.val i (X.ι (v333374 (fun j => ∑ a, c f (κ j) a • v a) (w386598 t k T b)))) ≤
          v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) ^ 2 ^ m /
            v542752 (v485645 w) (w581994 X Φ₁ (w380655 X v) i w) ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), w225198]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (w984379 b) κ
    have hP : ∀ (κ : Fin m → Fin r) j,
        v485645 w (𝒮.𝔸.val i (Matrix.mulVec e (X.w628129 v (f (κ j))) (I j))) ≤ bound 𝒮 lam i w := by
      intro κ j
      rw [w225198]
      exact hE (I j) w (f (κ j)) (hf (κ j)).1 (hf (κ j)).2
    have hY : ∀ b, v485645 w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-(k : ℝ)) i w := fun b => by
      rw [w225198]; exact hy w b
    have hb := w061621 (v485645 w)
      (fun κ j => 𝒮.𝔸.val i (Matrix.mulVec e (X.w628129 v (f (κ j))) (I j)))
      (𝒮.𝔸.val i (X.ι (w720056 t k T))) (fun b => 𝒮.𝔸.val i (y b))
      (fun κ b => 𝒮.𝔸.val i (X.ι (v333374 (fun j => ∑ a, c f (κ j) a • v a) (w386598 t k T b))))
      _ _ _ (w389382 𝒮 lam i w).le (w389382 𝒮 _ i w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY w571209
    rw [hG] at hb
    have w436055 : 𝒮.𝔸.val i (∑ α, (∏ j, e (I j) (α j)) * w723585 X v t y α) =
        ∑ κ : Fin m → Fin r, (∏ j, 𝒮.𝔸.val i (Matrix.mulVec e (X.w628129 v (f (κ j))) (I j))) *
          (𝒮.𝔸.val i (X.ι (w720056 t k T)) * ∑ b, 𝒮.𝔸.val i (y b) *
            𝒮.𝔸.val i (X.ι (v333374 (fun j => ∑ a, c f (κ j) a • v a) (w386598 t k T b)))) :=
      (congrArg (𝒮.𝔸.val i) (w964759 leading X t ht v y w800715 e f (c f) hcf T I)).trans
        (hz (fun q => ⟨f q, (hf q).1⟩, T))
    have hq : v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) ^ 2 ^ m /
        v542752 (v485645 w) (w581994 X Φ₁ (w380655 X v) i w) ^ 2 ^ m *
          v542752 (v485645 w) (w581994 X Φ₁ (w380655 X v) i w) ^ 2 ^ m =
        v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) ^ 2 ^ m := div_mul_cancel₀ _ (pow_pos hV₁ _).ne'
    show w440787 w _ * v542752 (v485645 w) (w581994 X Φ₁ (w380655 X v) i w) ^ 2 ^ m ≤
      w542240 (v485645 w) N * bound 𝒮 ((m : ℝ) * lam - k) i w ^ 1 *
        (v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) ^ 2 ^ m *
          ∏ j, max 1 (w440787 w (𝒮.𝔸.val i (X.ι (t j)))) ^ k)
    rw [← w225198, w436055, ← w094753]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = w542240 (v485645 w) N * (bound 𝒮 lam i w ^ m * bound 𝒮 (-(k : ℝ)) i w) *
          (∏ j, max 1 (w440787 w (𝒮.𝔸.val i (X.ι (t j)))) ^ k) *
            (v542752 (v485645 w) (w581994 X Φ' (w380655 X v) i w) ^ 2 ^ m /
              v542752 (v485645 w) (w581994 X Φ₁ (w380655 X v) i w) ^ 2 ^ m *
                v542752 (v485645 w) (w581994 X Φ₁ (w380655 X v) i w) ^ 2 ^ m) := by ring
      _ = _ := by rw [hq]; ring
  have ha : Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U
      (nhds (((2 ^ m : ℕ) : ℝ) * X.w907786 Φ₁ (X.w628129 v))) := by
    have e1 : (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) =
        fun i => ((2 ^ m : ℕ) : ℝ) * (w927390 X Φ₁ v i / 𝒮.J i) := by
      funext i
      simp only [a, Real.log_pow, w927390]
      rw [← mul_finsum]
      ring
    rw [e1]
    exact w432129.const_mul _
  have ha' : Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U
      (nhds (((2 ^ m : ℕ) : ℝ) * X.w907786 Φ' (X.w628129 v) + k * ∑ j, h j)) := by
    have w736499 := (w537308.const_mul (((2 ^ m : ℕ) : ℝ))).add
      ((tendsto_finsetSum Finset.univ fun j _ => hh j).const_mul (k : ℝ))
    refine w736499.congr' ?_
    filter_upwards [hv', hT] with i hv' hT
    rw [w990265 i hv'.1, (w720039 _ _ _ _ hv'.2 fun j => (w385970 w683356 (hT j)).1).2]
    simp only [w927390, v734643]
    rw [← Finset.sum_div]
    ring
  have key := w743221 𝒮 a a' _ _ ((m : ℝ) * lam - k) N 1 _ hI hloc ha ha'
  have hs := w860526 Φ' w763155 w117265
  push_cast at key
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 ^ m)
  have h3 : (2 : ℝ) ^ m * (ε / 2 ^ m) = ε := by field_simp
  rw [mul_add, h3] at h2
  rw [mul_add, mul_one]
  linarith

end w439130.V.w564828.w772755
