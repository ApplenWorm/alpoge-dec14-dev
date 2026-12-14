import P.M75118

namespace w439130.w893729.w052580.w844756
open w614923 MvPolynomial Function

variable {A P S k ι : Type} [CommRing A] [CommRing P] [CommRing S] [Algebra A P] [Algebra A S] [Field k] [Algebra A k]
  [Fintype ι] [DecidableEq ι] {x : ι → P} {d : ι → Derivation A P P}

theorem w061043 [Algebra P k] [IsScalarTower A P k] (hc : v209447 x d) (y : ι → P)
    (h : ∀ D : Derivation A P k, (∀ i, D (y i) = 0) → D = 0) : algebraMap P k (v511422 d y) ≠ 0 := fun h0 => by
  rw [RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff] at h0
  obtain ⟨w, hw, e⟩ := h0
  have e' : ∀ s, (∑ i, (LinearMap.toSpanSingleton P k (w i)).compDer (d i)) s = ∑ i, d i s • w i := fun s => by
    have := map_sum (Derivation.coeFnAddMonoidHom (R := A) (A := P) (M := k))
      (fun i => (LinearMap.toSpanSingleton P k (w i)).compDer (d i)) Finset.univ
    exact (congr($this s)).trans (Finset.sum_apply _ _ _)
  have := h _ fun i => (e' _).trans (by simp only [Algebra.smul_def]; exact congr($e i))
  refine hw (funext fun i => ?_)
  have := (e' (x i)).symm.trans congr($this (x i))
  simpa [hc.dual] using this

theorem w592257 [Algebra P k] (M : Matrix ι ι P) (D : Derivation A P k) (h0 : algebraMap P k M.det = 0)
    (h : ∀ i j, algebraMap P k (M.adjugate i j) = 0) : D M.det = 0 := by
  have : (algebraMap P k).mapMatrix M * M.adjugate.map D = D M.det • (1 : Matrix ι ι k) := by
    ext i j
    have := congr(D ($(M.mul_adjugate) i j))
    rw [Matrix.mul_apply, map_sum] at this
    simp only [Derivation.leibniz, Algebra.smul_def (A := k), h, zero_mul, add_zero] at this
    refine this.trans ?_
    simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> simp
  have := congr(Matrix.det $this)
  rw [Matrix.det_mul, ← RingHom.map_det, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
  exact eq_zero_of_pow_eq_zero this.symm

omit [Fintype ι] in
theorem w079783 (y : ι → P) (a : ι) (p : P) : (Matrix.of fun i j => d j (update y a p i)) =
    (Matrix.of fun i j => d j (y i)).updateRow a fun j => d j p := by
  ext i j
  rw [Matrix.updateRow_apply, Matrix.of_apply, update_apply]
  split_ifs <;> rfl

theorem v301926 {n : ℕ} {x : Fin (n + 1) → P} {d : Fin (n + 1) → Derivation A P P} [Algebra P k] [IsScalarTower A P k]
    (hc : v209447 x d) (f : Fin n → P) (w513829 : ∀ p, algebraMap P k (v511422 d (Fin.cons p f)) = 0)
    (hN : ∀ D : Derivation A P k, (∀ i, D (f i) = 0) → (∀ p, D (v511422 d (Fin.cons p f)) = 0) → D = 0) :
    ∃ (i : Fin n) (u v : P), algebraMap P k (v511422 d (update (Fin.cons u f) i.succ v)) ≠ 0 := by
  by_contra! H
  refine w061043 hc (Fin.cons 0 f) (fun D hD => hN D (fun i => hD i.succ) fun p => w592257 _ D (w513829 p) fun i j => ?_) (w513829 0)
  have : (Pi.single i 1 : Fin (n + 1) → P) = fun l => d l (x i) := by
    ext l; rw [hc.dual, Pi.single_apply]
  rw [Matrix.adjugate_apply, this, ← w079783]
  refine Fin.cases ?_ (fun j => H j p _) j
  rw [Fin.update_cons_zero]
  exact w513829 _

theorem v036057 (hc : v209447 x d) {a b : ι} (hab : a ≠ b) : ∃ e : Fin 2 → Derivation A _ _,
    v209447 (fun i => Ideal.Quotient.mk (Ideal.span (x '' {l | l ≠ a ∧ l ≠ b})) (x (![a, b] i))) e := by
  let p : MvPolynomial ι A →ₐ[A] MvPolynomial (Fin 2) A := aeval fun l => if l = a then X 0 else if l = b then X 1 else 0
  have hp : p.comp (rename ![a, b]) = .id A _ := by
    refine MvPolynomial.algHom_ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp [p, hab.symm]
  refine w024250 (w904610 _ p.toRingHom (Ideal.Quotient.mk _) _ hc.v508129
    (fun z => ⟨rename ![a, b] z, congr($hp z)⟩) Ideal.Quotient.mk_surjective ?_ ?_)
  · refine congrArg AlgHom.toRingHom (?_ : (aeval _).comp p = (Ideal.Quotient.mkₐ A _).comp (aeval x))
    refine MvPolynomial.algHom_ext fun l => ?_
    simp only [p, AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span ⟨l, ⟨h1, h2⟩, rfl⟩
  · rw [Ideal.mk_ker, Ideal.span_le]
    rintro _ ⟨l, hl, rfl⟩
    have := Ideal.mem_map_of_mem (aeval (R := A) x).toRingHom
      (show X l ∈ RingHom.ker p.toRingHom by simp [p, RingHom.mem_ker, hl.1, hl.2])
    simpa using this

theorem w588780 [Algebra P S] [IsScalarTower A P S] (hc : v209447 x d) (y : ι → P) {a b : ι} (hab : a ≠ b)
    (hy : ∀ l, l ≠ a → l ≠ b → algebraMap P S (y l) = 0) {e : Fin 2 → Derivation A S S}
    (he : v209447 (fun i => algebraMap P S (y (![a, b] i))) e) (hu : IsUnit (algebraMap P S (v511422 d y))) (p g : P) :
    algebraMap P S (v511422 d (update (update y a p) b g)) =
      e 0 (algebraMap P S g) * algebraMap P S (v511422 d (update (update y a p) b (y a))) +
        e 1 (algebraMap P S g) * algebraMap P S (v511422 d (update y a p)) := by
  set φ := algebraMap P S
  rw [RingHom.map_det] at hu
  set J := φ.mapMatrix (Matrix.of fun i j => d j (y i)) with w513829
  obtain ⟨c, hc'⟩ : ∃ c : ι → S, ∀ j, φ (d j g) = ∑ l, c l * φ (d j (y l)) :=
    ⟨Matrix.vecMul (fun j => φ (d j g)) J⁻¹, fun j => by
      have := Matrix.vecMul_vecMul (fun j => φ (d j g)) J⁻¹ J
      rw [J.nonsing_inv_mul hu, Matrix.vecMul_one] at this
      exact congr($this.symm j)⟩
  have h1 : ∀ E : Derivation A S S, E (φ g) = c a * E (φ (y a)) + c b * E (φ (y b)) := fun E => by
    have ch : ∀ s, E (φ s) = ∑ j, φ (d j s) * E (φ (x j)) := fun s => by
      have := hc.v113546 (E.compAlgebraMap P) s
      simp only [Algebra.smul_def] at this
      exact this
    rw [← Fintype.sum_eq_add (f := fun l => c l * E (φ (y l))) a b hab fun l hl => by simp [hy l hl.1 hl.2], ch]
    simp only [hc', ch (y _), Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have ha : e 0 (φ g) = c a := by
    rw [h1, show e 0 (φ (y a)) = _ from he.dual 0 0, show e 0 (φ (y b)) = _ from he.dual 0 1]; simp
  have hb : e 1 (φ g) = c b := by
    rw [h1, show e 1 (φ (y a)) = _ from he.dual 1 0, show e 1 (φ (y b)) = _ from he.dual 1 1]; simp
  simp only [v511422, RingHom.map_det, w079783 (update y a p), RingHom.mapMatrix_apply, Matrix.map_updateRow]
  set N := (Matrix.of fun i j => d j (update y a p i)).map φ
  have : (φ ∘ fun j => d j g) = c a • (φ ∘ fun j => d j (y a)) + ∑ l, update c a 0 l • N l := by
    ext j
    simp only [comp_apply, hc', Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ (Finset.mem_univ a), update_self,
      zero_mul, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [N, Finset.ne_of_mem_erase hl]
  rw [this, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_sum, update_of_ne hab.symm, ha, hb,
    smul_eq_mul]

theorem w070299 (y : ι → P) {a b : ι} (hab : a ≠ b) : v511422 d (update y b (y a)) = 0 := by
  rw [v511422, w079783]
  exact Matrix.det_updateRow_eq_zero hab

theorem w645437 (y : ι → P) {a b : ι} (hab : a ≠ b) : v511422 d (update (update y a (y b)) b (y a)) = -v511422 d y := by
  have := Matrix.det_permute (Equiv.swap a b) (Matrix.of fun i j => d j (y i))
  rw [Equiv.Perm.sign_swap hab] at this
  rw [update_comm hab, ← Equiv.comp_swap_eq_update]
  exact this.trans (by simp)

end w439130.w893729.w052580.w844756
