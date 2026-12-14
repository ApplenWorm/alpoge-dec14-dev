import P.M50088
import P.M21856

set_option autoImplicit false
noncomputable section
namespace w228282.w642562
open MvPolynomial
open Filter (Germ atTop eventually_ge_atTop eventually_congr)

theorem w468006 {R A B σ : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (x : σ → A)
    (p : MvPolynomial σ R) : aeval (fun i => φ (x i)) p = φ (aeval x p) := by
  induction p using MvPolynomial.induction_on <;> simp [*]
section
variable {k F : Type} [Field k] [Field F] [Algebra k F]
theorem w048238 {ι : Type} [Fintype ι] (D : Derivation k F F) (y : ι → F) (G : MvPolynomial ι ℤ) :
    D (aeval y G) = ∑ j, aeval y (pderiv j G) * D (y j) := by
  have e : ∀ G : MvPolynomial ι ℤ, aeval y (map (algebraMap ℤ k) G) = aeval y G := fun G => aeval_map_algebraMap k y G
  rw [← e, w228282.K.w949358]
  simp only [pderiv_map, e]
theorem w722947 (D : Derivation k F F) (a b : F) : b ^ 2 * D (a / b) = D a * b - a * D b := by
  by_cases h : b = 0
  · simp [h]
  rw [D.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]; field_simp
theorem w444260 [CharZero k] {ι : Type} [Fintype ι] (z : ι → F) : ∃ I : Finset ι, AlgebraicIndependent k (fun i : I => z i) ∧
    ∀ (𝕂 : IntermediateField k F) (N : Submodule 𝕂 F) (D : Derivation k F F), (∀ i, z i ∈ 𝕂) → (∀ i ∈ I, D (z i) ∈ N) →
      ∀ j, D (z j) ∈ N := by
  classical
  obtain ⟨I, hI, hm⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset ι => AlgebraicIndependent k (fun i : I => z i)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, algebraicIndependent_empty_type⟩⟩
  have hI := (Finset.mem_filter.1 hI).2
  refine ⟨I, hI, fun 𝕂 N D hz hD j => ?_⟩
  by_cases hj : j ∈ I
  · exact hD j hj
  obtain ⟨G, g1, g2, w731638⟩ := w228282.K.w523024 hI hj fun h => by
    have := hm _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    rw [Finset.card_insert_of_notMem hj] at this
    omega
  have mem : ∀ P : MvPolynomial ι k, aeval z P ∈ 𝕂 := fun P => by
    have := w468006 𝕂.val (fun i => (⟨z i, hz i⟩ : 𝕂)) P
    exact (show aeval z P = _ from this) ▸ Subtype.prop _
  have e := w228282.K.w949358 D z G
  rw [g2, map_zero, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at e
  have : D (z j) = (aeval z (pderiv j G))⁻¹ * -∑ i ∈ Finset.univ.erase j, aeval z (pderiv i G) * D (z i) := by
    rw [← eq_neg_of_add_eq_zero_left e.symm, inv_mul_cancel_left₀ w731638]
  rw [this]
  refine N.smul_mem ⟨_, inv_mem (mem _)⟩ (neg_mem (N.sum_mem fun i hi => ?_))
  by_cases c : i ∈ I
  · exact N.smul_mem ⟨_, mem _⟩ (hD i c)
  rw [pderiv_eq_zero_of_notMem_vars fun x => (Finset.mem_insert.1 (g1 x)).elim (Finset.ne_of_mem_erase hi) c]
  simp
theorem v977736 [CharZero k] {κ ν : Type} [Fintype κ] (ξ : ν → F) (t : κ → ν) (h : AlgebraicIndependent k (ξ ∘ t))
    (H : ∀ D : Derivation k F F, (∀ a, D (ξ (t a)) = 0) → ∀ j, D (ξ j) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range ξ)) = Fintype.card κ := by
  classical
  let E := IntermediateField.adjoin k (Set.range ξ)
  let T : κ → E := fun a => ⟨ξ (t a), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  have hT : AlgebraicIndependent k T := AlgebraicIndependent.of_comp E.val h
  have : IsTranscendenceBasis k T := hT.isTranscendenceBasis_iff.2 fun κ' w hw j e c => by
    by_contra! n
    obtain ⟨D, hD⟩ := w228282.K.w463765 k F κ' (E.val ∘ w) (hw.map' E.val.injective) (Pi.single c 1)
    have z := H D fun a => by
      have := hD (j a)
      rwa [Pi.single_eq_of_ne (n a), Function.comp_apply, show w (j a) = T a from congrFun e a] at this
    have : ∀ x ∈ E, D x = 0 := fun x hx => by
      induction hx using IntermediateField.adjoin_induction with
      | mem x h => obtain ⟨j, rfl⟩ := h; exact z j
      | algebraMap x => simp
      | add x y _ _ a b => simp [a, b]
      | inv x _ a => simp [D.leibniz_inv, a]
      | mul x y _ _ a b => simp [a, b]
    have e1 := hD c
    rw [Pi.single_eq_same, show D ((E.val ∘ w) c) = 0 from this _ (w c).2] at e1
    exact zero_ne_one e1
  rw [← this.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
end

theorem w670036 {k σ τ : Type} [Field k] (f : σ → MvPolynomial τ k) (h : ∀ s, (f s).totalDegree ≤ 1) (P : MvPolynomial σ k) :
    (aeval f P).totalDegree ≤ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_) (le_totalDegree hd))
  exact (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (h i))
theorem w504205 {R S σ : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) :
    (map f P).totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset f P)
theorem w307009 {k σ X R : Type} [Field k] [Infinite k] [Fintype R] (t : X → σ → k) (n : ℕ)
    (h : ∀ P : MvPolynomial σ k, P ≠ 0 → P.totalDegree ≤ n → ∃ x, eval (t x) P ≠ 0) (P : MvPolynomial (σ × R) k)
    (P0 : P ≠ 0) (d : P.totalDegree ≤ n) : ∃ x : R → X, eval (fun v => t (x v.2) v.1) P ≠ 0 := by
  classical
  have : ∀ s : Finset R, ∃ a : R → σ → k, eval (fun v => a v.2 v.1) P ≠ 0 ∧ ∀ i ∈ s, ∃ x, a i = t x := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      by_contra! c
      exact P0 (MvPolynomial.funext fun a => by
        rw [map_zero]; exact not_not.1 fun n => by simpa using c (fun i l => a (l, i)) n)
    | insert i s _ ih =>
      obtain ⟨a, a0, ha⟩ := ih
      let f : σ × R → MvPolynomial σ k := fun v => if v.2 = i then MvPolynomial.X v.1 else C (a v.2 v.1)
      have e : ∀ y, eval y (aeval f P) = eval (fun v => Function.update a i y v.2 v.1) P := fun y => by
        rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
        refine (w468006 (aeval y) f P).symm.trans (congrArg (fun u => aeval u P) (_root_.funext fun v => ?_))
        by_cases c : v.2 = i <;> simp [f, c]
      obtain ⟨x, hx⟩ := h (aeval f P) (fun c => a0 (by
          have := e (a i)
          rw [c, map_zero, Function.update_eq_self] at this
          exact this.symm))
        ((w670036 f (fun v => by by_cases c : v.2 = i <;> simp [f, c]) P).trans d)
      refine ⟨Function.update a i (t x), e _ ▸ hx, fun j hj => ?_⟩
      by_cases c : j = i
      · exact ⟨x, by simp [c]⟩
      · simpa [c] using ha j ((Finset.mem_insert.1 hj).resolve_left c)
  obtain ⟨a, a0, ha⟩ := this Finset.univ
  choose x hx using fun i => ha i (Finset.mem_univ i)
  exact ⟨x, by simpa only [hx] using a0⟩

theorem w630204 {𝒰 : Filter ℕ} (hU : 𝒰 ≤ atTop) {k : ℕ → Type} [∀ m, Field (k m)] {G : Type} [Field G] (φ : (∀ m, k m) →+* G)
    (hφ : ∀ a b, φ a = φ b ↔ ∀ᶠ m in 𝒰, a m = b m) {σ : Type} [Finite σ] {Y : ℕ → Type} (t : ∀ m, Y m → σ → k m)
    (h : ∀ m (P : MvPolynomial σ (k m)), P ≠ 0 → P.totalDegree ≤ m → ∃ x, eval (t m x) P ≠ 0) (F : Subfield G)
    [Countable F] (hF : ∀ a ∈ F, ∃ b, φ b = a) : ∃ x : ∀ m, Y m, AlgebraicIndependent F fun s => φ fun m => t m (x m) s := by
  classical
  have : Countable (MvPolynomial σ F) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  obtain ⟨en, w841737⟩ := exists_surjective_nat (MvPolynomial σ F)
  have : ∀ P : MvPolynomial σ F, ∃ Q, map φ Q = map (algebraMap F G) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => obtain ⟨b, e⟩ := hF a a.2; exact ⟨C b, by rw [map_C, map_C, e]; rfl⟩
    | add p q a b => obtain ⟨a, e⟩ := a; obtain ⟨b, e'⟩ := b; exact ⟨a + b, by rw [map_add, map_add, e, e']⟩
    | mul_X p i a => obtain ⟨a, e⟩ := a; exact ⟨a * X i, by rw [map_mul, map_mul, e, map_X, map_X]⟩
  choose Q hQ using fun n => this (en n)
  obtain ⟨q, hq⟩ : ∃ q : ℕ → ∀ m, MvPolynomial σ (k m), ∀ n m, q n m = map (Pi.evalRingHom k m) (Q n) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → ℕ, ∀ n m, (q n m).totalDegree ≤ D n := ⟨fun n => (Q n).totalDegree, fun n m => by
    rw [hq]; exact w504205 _ _⟩
  obtain ⟨N, w966260, N2⟩ : ∃ N : ℕ → ℕ, (∀ m, ∑ n ∈ Finset.range (N m), D n ≤ m) ∧
      ∀ n m, n + 1 + ∑ n ∈ Finset.range (n + 1), D n ≤ m → n < N m :=
    ⟨fun m => Nat.findGreatest (fun N => ∑ n ∈ Finset.range N, D n ≤ m) m,
      fun m => Nat.findGreatest_spec (P := fun N => ∑ n ∈ Finset.range N, D n ≤ m) (Nat.zero_le m) (by simp),
      fun n m a => Nat.le_findGreatest (P := fun N => ∑ n ∈ Finset.range N, D n ≤ m) (m := n + 1) (by omega) (by omega)⟩
  choose x hx using fun m => h m (∏ n ∈ Finset.range (N m) with q n m ≠ 0, q n m)
    (Finset.prod_ne_zero_iff.2 fun n hn => (Finset.mem_filter.1 hn).2) ((totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans ((Finset.sum_le_sum fun n _ => hD n m).trans (w966260 m))))
  refine ⟨x, algebraicIndependent_iff.2 fun P hP => ?_⟩
  obtain ⟨n, rfl⟩ := w841737 P
  have e : φ (eval (fun s m => t m (x m) s) (Q n)) = φ 0 := by
    rw [map_zero, ← hP, aeval_def, ← eval_map, ← hQ, eval_map]; exact eval₂_comp _ _ _
  have z : ∀ᶠ m in 𝒰, q n m = 0 := by
    filter_upwards [(hφ _ _).1 e, hU (eventually_ge_atTop (n + 1 + ∑ n ∈ Finset.range (n + 1), D n))] with m a b
    by_contra c
    have := hx m
    rw [map_prod] at this
    refine Finset.prod_ne_zero_iff.1 this n (Finset.mem_filter.2 ⟨Finset.mem_range.2 (N2 n m b), c⟩) ?_
    rw [hq, eval_map]
    exact (eval₂_comp (Pi.evalRingHom k m) (fun s m => t m (x m) s) _).symm.trans a
  refine map_injective _ (algebraMap F G).injective ?_
  rw [← hQ, map_zero]
  ext d
  have : φ ((Q n).coeff d) = φ 0 := (hφ _ _).2 (z.mono fun m a => by
    simpa [hq, coeff_map] using congrArg (fun P : MvPolynomial σ (k m) => P.coeff d) a)
  simpa [coeff_map] using this

namespace w334845
variable (S : w334845)
def φ : (∀ m, S.k m) →+* S.G :=
  (Germ.coeRingHom _).comp (Pi.ringHom fun m => (algebraMap (S.k m) ℂ).comp (Pi.evalRingHom _ m))
lemma w514851 {a b : ∀ m, S.k m} : S.φ a = S.φ b ↔ ∀ᶠ m in (S.𝒰 : Filter ℕ), a m = b m :=
  Germ.coe_eq.trans (eventually_congr (.of_forall fun _ => Subtype.ext_iff.symm))
lemma w604673 (a : ∀ m, S.k m) : S.φ a⁻¹ = (S.φ a)⁻¹ := rfl
instance : CharZero S.G := ((Germ.coeRingHom (S.𝒰 : Filter ℕ)).comp (Pi.constRingHom ℕ ℂ)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
def w216463 : Subfield S.G := { S.φ.range with inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, S.w604673 a⟩ }
end w334845

theorem w380902 {k α : Type} [Field k] (v : AbsoluteValue k ℝ) {s : ℝ} (s0 : 0 ≤ s)
    (h : ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) (T : Finset α) (f : α → k) {B : ℝ} (w858269 : 0 ≤ B)
    (hf : ∀ a, v (f a) ≤ B) : v (∑ a ∈ T, f a) ≤ Real.exp s ^ T.card * B := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using w858269
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    exact (h _ _).trans (mul_le_mul_of_nonneg_left (max_le ((hf a).trans
      (le_mul_of_one_le_left w858269 (one_le_pow₀ (Real.one_le_exp s0)))) ih) (Real.exp_nonneg s))
def w044709 {k ι o : Type} [Field k] [Fintype o] [DecidableEq o] (W : o → ι → k) (I : o → ι) : k :=
  (Matrix.of fun j i => W j (I i)).det
theorem w042749 {k ι : Type} [Field k] [Fintype ι] {g : ℕ} (v : AbsoluteValue k ℝ) {s : ℝ} (s0 : 0 ≤ s)
    (h : ∀ p q, v (p + q) ≤ Real.exp s * max (v p) (v q)) (W : Option (Fin g) → ι → k) (d : Fin g → ι → ι → k)
    (hd : ∀ l b b', W none b' ^ 2 * d l b b' = W (some l) b * W none b' - W none b * W (some l) b') (x0 : W none ≠ 0)
    (p0 : w044709 W ≠ 0) : ∃ (b₀ : ι) (J : Fin g → ι), (Matrix.of fun l l' => d l (J l') b₀).det ≠ 0 ∧
      (∀ b, v (W none b / W none b₀) ≤ 1) ∧ Real.log (⨆ I, v (w044709 W I)) - (g + 1) * Real.log (⨆ b, v (W none b)) ≤
        Real.log (v (Matrix.of fun l l' => d l (J l') b₀).det) + (g + 1) * s := by
  classical
  obtain ⟨b₁, h1⟩ := Function.ne_iff.1 x0
  have : Nonempty ι := ⟨b₁⟩
  obtain ⟨b₀, hb⟩ := Finite.exists_max fun b => v (W none b)
  obtain ⟨J, w513829⟩ := Finite.exists_max fun J : Fin g → ι => v (Matrix.of fun l l' => d l (J l') b₀).det
  have p : 0 < v (W none b₀) := (v.pos h1).trans_le (hb b₁)
  have n0 : W none b₀ ≠ 0 := v.pos_iff.1 p
  have key : ∀ I, v (w044709 W I) ≤ Real.exp s ^ (g + 1) * (v (W none b₀) ^ (g + 1) * v (Matrix.of fun l l' => d l (J l') b₀).det) :=
    fun I => by
    rw [w044709, Matrix.det_eq_of_forall_row_eq_smul_add_const (B := Matrix.of fun j i => j.elim (W none (I i)) fun l =>
      W none b₀ * d l (I i) b₀) (fun j => j.elim 0 fun l => W (some l) b₀ / W none b₀) none rfl ?_,
      ← Matrix.det_submatrix_equiv_self (_root_.finSuccEquiv g), Matrix.det_succ_row_zero]
    · refine (w380902 v s0 h _ _ (B := v (W none b₀) ^ (g + 1) * v (Matrix.of fun l l' => d l (J l') b₀).det) (by positivity)
        fun j => ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
      have : ((Matrix.of fun (j : Option (Fin g)) i => j.elim (W none (I i)) fun l => W none b₀ * d l (I i) b₀).submatrix
          (_root_.finSuccEquiv g) (_root_.finSuccEquiv g)).submatrix Fin.succ j.succAbove =
          W none b₀ • Matrix.of fun l l' => d l (I (_root_.finSuccEquiv g (j.succAbove l'))) b₀ := by ext l l'; simp
      rw [this, Matrix.det_smul, map_mul, map_mul, map_mul, map_pow, map_pow, v.map_neg, map_one, one_pow, one_mul,
        Fintype.card_fin, pow_succ', mul_assoc]
      exact mul_le_mul (by simpa using hb _) (mul_le_mul_of_nonneg_left (w513829 _) (by positivity)) (by positivity) p.le
    · rintro (_ | l) i
      · simp
      · simp only [Matrix.of_apply, Option.elim]
        field_simp
        linear_combination -hd l (I i) b₀
  obtain ⟨I₁, h2⟩ := Function.ne_iff.1 p0
  have q := (v.pos h2).trans_le (key I₁)
  have w109557 : 0 < v (Matrix.of fun l l' => d l (J l') b₀).det := by
    refine (v.nonneg _).lt_of_ne fun c => ?_
    rw [← c] at q; simp at q
  refine ⟨b₀, J, v.pos_iff.1 w109557, fun b => by rw [map_div₀]; exact div_le_one_of_le₀ (hb b) p.le, ?_⟩
  have a1 := Real.log_le_log ((v.pos h2).trans_le (le_ciSup (Set.finite_range fun I => v (w044709 W I)).bddAbove I₁)) (ciSup_le key)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) w109557.ne', Real.log_pow, Real.log_pow,
    Real.log_exp] at a1
  rw [le_antisymm (ciSup_le hb) (le_ciSup (Set.finite_range fun b => v (W none b)).bddAbove b₀)]
  push_cast at a1
  linarith
end w228282.w642562
