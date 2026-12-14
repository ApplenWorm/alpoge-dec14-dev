import Mathlib
set_option autoImplicit false
noncomputable section
namespace w399838.C.w872037
open Matrix Finset
section
variable {M : Type} [CommRing M] {S : Subring M} {u a b : M} {e e' : ℕ}
def w353565 (S : Subring M) (u : M) (e : ℕ) (a : M) : Prop := u ^ e * a ∈ S
theorem w353565.v376620 (h : a ∈ S) : w353565 S u 0 a := by rwa [w353565, pow_zero, one_mul]
theorem w353565.v651521 (h : w353565 S 1 e a) : a ∈ S := by rwa [w353565, one_pow, one_mul] at h
theorem w353565.mul (h : w353565 S u e a) (h' : w353565 S u e' b) : w353565 S u (e + e') (a * b) := by
  rw [w353565, pow_add, mul_mul_mul_comm]; exact mul_mem h h'
theorem w353565.mono (hu : u ∈ S) (h : w353565 S u e a) (l : e ≤ e') : w353565 S u e' a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' l
  rw [w353565, pow_add, mul_assoc]; exact mul_mem (pow_mem hu d) h
theorem w353565.v078602 {ι : Type} {s : Finset ι} {f : ι → M} (h : ∀ i ∈ s, w353565 S u e (f i)) : w353565 S u e (∑ i ∈ s, f i) := by
  rw [w353565, mul_sum]; exact sum_mem h
theorem w353565.v227210 {ι : Type} {s : Finset ι} {f : ι → M} {d : ι → ℕ} (h : ∀ i ∈ s, w353565 S u (d i) (f i)) :
    w353565 S u (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  rw [w353565, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]; exact prod_mem h
theorem w353565.pow (h : w353565 S u e a) (n : ℕ) : w353565 S u (e * n) (a ^ n) := by
  rw [w353565, pow_mul, ← mul_pow]; exact pow_mem h n
theorem w353565.det {n : ℕ} {A : Matrix (Fin n) (Fin n) M} (h : ∀ i j, w353565 S u e (A i j)) : w353565 S u (n * e) A.det := by
  rw [det_apply']
  refine w353565.v078602 fun σ _ => ?_
  simpa using (w353565.v376620 (u := u) (intCast_mem S (Equiv.Perm.sign σ))).mul (w353565.v227210 (s := univ) fun i _ => h (σ i) i)
theorem w353565.v179057 (hu : u ∈ S) {n : ℕ} {A : Matrix (Fin n) (Fin n) M} (h : ∀ i j, w353565 S u e (A i j)) (i j : Fin n) :
    w353565 S u (n * e) (A.adjugate i j) := by
  rw [adjugate_apply]
  refine w353565.det fun p q => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    exacts [(w353565.v376620 (one_mem S)).mono hu e.zero_le, (w353565.v376620 (zero_mem S)).mono hu e.zero_le]
  · exact h p q
theorem w353565.w107538 {R : Type} [CommRing R] [Algebra R M] (δ : Derivation R M M) (hu : u ∈ S) (hδ : ∀ a ∈ S, δ a ∈ S) (h : w353565 S u e a) :
    w353565 S u (e + 1) (δ a) := by
  have : u ^ (e + 1) * δ a = u * δ (u ^ e * a) - e * δ u * (u ^ e * a) := by
    rcases e with _ | e
    · simp
    · simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]; ring
  rw [w353565, this]
  exact sub_mem (mul_mem hu (hδ _ h)) (mul_mem (mul_mem (natCast_mem S e) (hδ u hu)) h)
theorem w353565.v817012 {ι κ κ' : Type} [Fintype κ] {A : Matrix ι κ M} {B : Matrix κ κ' M} (h : ∀ i j, w353565 S u e (A i j))
    (h' : ∀ i j, w353565 S u e' (B i j)) (i : ι) (j : κ') : w353565 S u (e + e') ((A * B) i j) := w353565.v078602 fun k _ => (h i k).mul (h' k j)
theorem w353565.v489398 {ι : Type} [Fintype ι] {x y : ι → M} {A : Matrix ι ι M} (h : ∀ i, w353565 S u e (x i)) (hA : ∀ i j, A i j ∈ S)
    (h' : ∀ i, w353565 S u e' (y i)) : w353565 S u (e + e') (x ⬝ᵥ A *ᵥ y) :=
  w353565.v078602 fun i _ => (h i).mul (w353565.v078602 fun j _ => by simpa using (w353565.v376620 (hA i j)).mul (h' j))
theorem w353565.ev {A : Type} [CommRing A] {N d : ℕ} (hu : u ∈ S) (φ : A →+* M) (hφ : ∀ a, φ a ∈ S) {y : Fin N → M}
    (h : ∀ i, w353565 S u e (y i)) (Q : MvPolynomial (Fin N) A) (l : Q.totalDegree ≤ d) : w353565 S u (e * d) (Q.eval₂ φ y) := by
  rw [MvPolynomial.eval₂_eq']
  refine w353565.v078602 fun m hm => ((w353565.v376620 (hφ _)).mul (w353565.v227210 (s := univ) fun i _ => (h i).pow (m i))).mono hu ?_
  rw [zero_add, ← mul_sum]
  refine Nat.mul_le_mul_left _ (le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans l))
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
open MvPolynomial in
theorem w353565.w582664 {A : Type} [CommRing A] {N N' d : ℕ} (hu : u ∈ S) (φ : A →+* M) (hφ : ∀ a, φ a ∈ S) {g : Matrix (Fin N) (Fin N') M}
    (h : ∀ i j, w353565 S u e (g i j)) (Q : MvPolynomial (Fin N) A) (l : Q.totalDegree ≤ d) (m : Fin N' →₀ ℕ) :
    w353565 S u (e * d) ((eval₂ (C.comp φ) (g.map C *ᵥ X) Q : MvPolynomial (Fin N') M).coeff m) := by
  have c : ∀ a ∈ S, (C a : MvPolynomial (Fin N') M) ∈ (map S.subtype).range := fun a k => ⟨C ⟨a, k⟩, map_C _ _⟩
  obtain ⟨p, hp⟩ := w353565.ev (e := e) (c u hu) (C.comp φ) (fun a => c _ (hφ a)) (y := g.map C *ᵥ X) (fun i => w353565.v078602 fun j _ => by
    show C u ^ e * (C (g i j) * X j) ∈ _
    rw [← mul_assoc, ← map_pow, ← map_mul]
    exact mul_mem (c _ (h i j)) ⟨X j, map_X _ _⟩) Q l
  rw [w353565, ← coeff_C_mul, map_pow, ← hp, coeff_map]
  exact (p.coeff m).2
theorem w430380 {ι κ : Type} [Fintype κ] {A : Matrix ι κ M} {x : κ → M} (h : ∀ i j, A i j ∈ S) (h' : ∀ j, x j ∈ S) (i : ι) :
    (A *ᵥ x) i ∈ S := S.sum_mem fun j _ => S.mul_mem (h i j) (h' j)
theorem w444512 {n : ℕ} {Z : Matrix (Fin n) (Fin n) M} (h : ∀ i j, Z i j ∈ S) (ha : a ∈ S) (i j : Fin n) : 
    (1 - Z + a • Z ^ 2 : Matrix (Fin n) (Fin n) M) i j ∈ S := by
  rw [sq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply]
  refine S.add_mem (S.sub_mem ?_ (h i j)) (S.mul_mem ha (S.sum_mem fun l _ => S.mul_mem (h i l) (h l j)))
  split_ifs
  exacts [one_mem _, zero_mem _]
theorem w683787 {n : ℕ} (c : Fin n → Matrix (Fin n) (Fin n) ℤ) {x : Fin n → M} (h : ∀ j, x j ∈ S) (i j : Fin n) :
    (∑ k, x k • (c k).map (Int.cast : ℤ → M)) i j ∈ S := by
  rw [Matrix.sum_apply]
  exact S.sum_mem fun k _ => S.mul_mem (h k) (intCast_mem S (c k i j))
end
theorem inv_mem' {M : Type} [Field M] (S : Subfield M) {n : ℕ} {A : Matrix (Fin n) (Fin n) M} (h : ∀ i j, A i j ∈ S) (i j : Fin n) :
    A⁻¹ i j ∈ S := by
  have p : ∀ i j, w353565 S.toSubring 1 0 (A i j) := fun i j => .v376620 (h i j)
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv']
  exact mul_mem (inv_mem (show A.det ∈ S from (w353565.det p).v651521)) (w353565.v179057 (one_mem _) p i j).v651521

theorem w307282 {M R : Type} [CommRing M] [CommRing R] [Algebra R M] {n : ℕ} (δ : Fin n → Derivation R M M) (Z : Fin (n + 1) → M)
    (τ : Fin n → M) (h : ∀ b, Z b.succ = τ b * Z 0) :
    (of fun i => Fin.cons (Z i) fun p => δ p (Z i) : Matrix (Fin (n + 1)) (Fin (n + 1)) M).det =
      Z 0 ^ (n + 1) * (of fun p b => δ p (τ b)).det := by
  rw [det_eq_of_forall_row_eq_smul_add_const (B := of (Fin.cons (Fin.cons (Z 0) fun p => δ p (Z 0))
    fun b => Fin.cons 0 fun p => Z 0 * δ p (τ b))) (Fin.cons 0 τ) 0 rfl fun i j => by
      refine Fin.cases ?_ (fun b => ?_) i
      · simp
      · refine Fin.cases ?_ (fun p => ?_) j <;> simp [h, add_comm],
    det_succ_column_zero, Fin.sum_univ_succ, sum_eq_zero fun p _ => by simp, ← det_transpose (of fun p b => δ p (τ b))]
  have := det_smul (of fun p b => δ p (τ b))ᵀ (Z 0)
  rw [Fintype.card_fin] at this
  rw [pow_succ', mul_assoc (Z 0), ← this]
  simp only [of_apply, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, add_zero, Fin.succAbove_zero]
  rfl

theorem v467982 {K C R X ι : Type} [Field K] [Field C] [Algebra K C] [CommRing R] [Algebra K R] [Fintype ι] (ev : X → R →ₐ[K] C)
    (ind : ∀ s : Set R, LinearIndepOn K id s → LinearIndepOn C (fun f x => ev x f) s) (H : R) (g : ι → R) (c : ι → C)
    (h : ∀ x, ev x H = ∑ i, c i * ev x (g i)) : ∃ q : ι → K, ∑ i, q i • g i = H := by
  rw [← Submodule.mem_span_range_iff_exists_fun]
  obtain ⟨s, -, s2, w624511⟩ := exists_linearIndependent K (Set.range g)
  rw [← s2]
  by_contra n
  have w131407 : H ∉ s := fun k => n (Submodule.subset_span k)
  refine ((linearIndepOn_insert w131407).1 (ind _ ((linearIndepOn_id_insert w131407).2 ⟨w624511, n⟩))).2 ?_
  have k : ∀ f ∈ Submodule.span K s, (fun x => ev x f) ∈ Submodule.span C ((fun f x => ev x f) '' s) := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f k => exact Submodule.subset_span ⟨f, k, rfl⟩
    | zero => simp only [map_zero]; exact zero_mem _
    | add a b _ _ p q => simp only [map_add]; exact add_mem p q
    | smul r a _ p => simp only [map_smul, Algebra.smul_def r (ev _ a)]; exact Submodule.smul_mem _ (algebraMap K C r) p
  rw [show (fun x => ev x H) = ∑ i, c i • fun x => ev x (g i) from funext fun x => by simp [h]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (k _ (s2 ▸ Submodule.subset_span ⟨i, rfl⟩))

theorem w375114 {R n : ℕ} (b : 65536 ≤ R) (l : n ≤ R) : (6 * n + 8) * R ≤ (ack 6)^[9] R ∧ 6 * n + 8 + (6 * n + 8) ≤ (ack 6)^[9] R := by
  have s : ∀ x, x ^ 2 ≤ ack 6 x := fun x =>
    (Nat.pow_le_pow_left ((lt_ack_right 3 x).le.trans (Nat.le_succ _)) 2).trans (ack_add_one_sq_lt_ack_add_three 3 x)
  have t : (R ^ 2) ^ 2 ≤ (ack 6)^[9] R := (((Nat.pow_le_pow_left (s R) 2).trans (s _)).trans_eq
    (show _ = (ack 6)^[2] R from rfl)).trans (Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) (by norm_num) R)
  have q : (6 * n + 8) * R ≤ (R ^ 2) ^ 2 := by
    rw [sq (R ^ 2)]; exact Nat.mul_le_mul (by nlinarith) (by nlinarith)
  exact ⟨q.trans t, le_trans (by nlinarith) (q.trans t)⟩
end w399838.C.w872037
