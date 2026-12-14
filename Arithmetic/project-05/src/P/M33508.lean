module
public import P.M70360
public import P.M00491

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

namespace w035064

variable {F : Type} [Field F] {δ : ℕ}

def w857647 (δ : ℕ) (i : Fin (δ + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (δ - i)

theorem w293598 (i : Fin (δ + 1)) : w857647 δ i 0 = i := by simp [w857647]

theorem w769669 (i : Fin (δ + 1)) : w857647 δ i 1 = δ - i := by simp [w857647]

theorem w842375 : Function.Injective (w857647 δ) := by
  intro i j h
  have h0 := congrArg (fun m => m 0) h
  simp only [w293598] at h0
  exact Fin.ext h0

theorem w854449 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ)
    {m : Fin 2 →₀ ℕ} (hm : p.coeff m ≠ 0) : ∃ i, w857647 δ i = m := by
  have h := hp hm
  have h2 : m 0 + m 1 = δ := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  refine ⟨⟨m 0, by omega⟩, ?_⟩
  ext j
  fin_cases j <;> simp [w857647]; omega

def w184149 (c : Fin (δ + 1) → F) : MvPolynomial (Fin 2) F := ∑ i, monomial (w857647 δ i) (c i)

theorem w441804 (c : Fin (δ + 1) → F) (i : Fin (δ + 1)) : (w184149 c).coeff (w857647 δ i) = c i := by
  simp [w184149, coeff_monomial, w842375.eq_iff]

theorem w786461 (c : Fin (δ + 1) → F) : (w184149 c).IsHomogeneous δ := by
  refine IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_monomial _ ?_
  simp only [w857647, map_add, Finsupp.degree_single]
  omega

theorem w477398 (c : Fin (δ + 1) → F) (t : F) : eval ![t, 1] (w184149 c) = ∑ i, c i * t ^ (i : ℕ) := by
  simp only [w184149, map_sum, eval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, w293598,
    w769669]
  simp

theorem w071964 {p : MvPolynomial (Fin 2) F} (hp : p.IsHomogeneous δ) :
    p = w184149 fun i => p.coeff (w857647 δ i) := by
  ext m
  by_cases h : ∃ i, w857647 δ i = m
  · obtain ⟨i, rfl⟩ := h
    rw [w441804]
  · have h1 : p.coeff m = 0 := by
      by_contra w713276
      exact h (w854449 hp w713276)
    have h2 : (w184149 fun i => p.coeff (w857647 δ i)).coeff m = 0 := by
      by_contra w713276
      exact h (w854449 (w786461 _) w713276)
    rw [h1, h2]

theorem w711690 {a y w : Fin 2 → F} (hw : w ≠ 0) (ha : v095923 a w = 0)
    (hy : v095923 y w = 0) : v095923 a y = 0 := by
  have key : ∀ j, v095923 a y * w j = 0 := by
    intro j
    simp only [v095923] at ha hy ⊢
    fin_cases j
    · simp only [Fin.zero_eta]
      linear_combination y 0 * ha - a 0 * hy
    · simp only [Fin.mk_one]
      linear_combination y 1 * ha - a 1 * hy
  by_contra h
  exact hw (funext fun j => by simpa [h] using key j)

theorem w587806 (f : w247009 F δ) {a : F} {y : Fin 2 → F} (ha : a ≠ 0)
    (hy : f.w504043 y) : f.w504043 (a • y) := by
  have hlift : ∀ (b : F) (x : Fin 2 → F), f.lift (b • x) = b ^ δ • f.lift x := by
    intro b x
    funext e
    simp only [w247009.lift, Pi.smul_apply, smul_eq_mul]
    have hp := f.homogeneous e
    rw [eval_eq, eval_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have w795580 : ∑ i ∈ d.support, d i = δ := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hd)
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w795580]
    ring
  have w453135 : ∀ n : ℕ, f.lift^[n] (a • y) = a ^ (δ ^ n) • f.lift^[n] y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hlift, ← pow_mul, pow_succ]
  obtain ⟨hy0, i, j, hij, hb⟩ := hy
  refine ⟨smul_ne_zero ha hy0, i, j, hij, ?_⟩
  rw [w453135, w453135]
  simp only [v095923, Pi.smul_apply, smul_eq_mul] at hb ⊢
  linear_combination a ^ δ ^ i * a ^ δ ^ j * hb

theorem w624642 (E : Subfield F) (f : w247009 F δ) (hE : ∀ t : F, f.w504043 ![t, 1] → t ∈ E)
    {y : Fin 2 → F} (hy : f.w504043 y) :
    ∃ w : Fin 2 → E, (fun j => (w j : F)) ≠ 0 ∧ v095923 y (fun j => (w j : F)) = 0 := by
  by_cases h1 : y 1 = 0
  · refine ⟨![1, 0], fun h => ?_, ?_⟩
    · simpa using congrFun h 0
    · simp [v095923, h1]
  · have hs : y 0 / y 1 ∈ E := by
      refine hE _ ?_
      have heq : (![y 0 / y 1, 1] : Fin 2 → F) = (y 1)⁻¹ • y := by
        funext j
        fin_cases j
        · simp [div_eq_inv_mul]
        · simp [h1]
      rw [heq]
      exact w587806 f (inv_ne_zero h1) hy
    refine ⟨![⟨_, hs⟩, 1], fun h => ?_, ?_⟩
    · simpa using congrFun h 1
    · simp only [v095923]
      simp
      field_simp
      ring

def w098999 {R : Type} [CommRing R] (s : R) (w : Fin 2 → R) (p : Fin 2 × Fin (δ + 1)) : R :=
  s ^ (p.2 : ℕ) * (if p.1 = 0 then w 1 else -w 0)

theorem w746977 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (s : R) (w : Fin 2 → R)
    (p : Fin 2 × Fin (δ + 1)) : φ (w098999 s w p) = w098999 (φ s) (fun j => φ (w j)) p := by
  simp [w098999, apply_ite φ]

theorem w962681 (s : F) (w : Fin 2 → F) (u : Fin 2 × Fin (δ + 1) → F) :
    ∑ p, w098999 s w p * u p = v095923 (fun e => eval ![s, 1] (w184149 fun i => u (e, i))) w := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [v095923, w477398, w098999, Finset.sum_mul]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem w156441 {α : Type} {s : Set α} {n : ℕ} (h : (n : ℕ∞) ≤ s.encard) :
    ∃ t : Fin n → α, Function.Injective t ∧ ∀ k, t k ∈ s := by
  obtain ⟨T, hTs, w236722⟩ := Set.exists_subset_encard_eq h
  have hfin : T.Finite := Set.finite_of_encard_eq_coe w236722
  have hcard : hfin.toFinset.card = n := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [w236722] at this
    exact_mod_cast this.symm
  let e := Finset.equivFinOfCardEq hcard
  exact ⟨fun k => (e.symm k : α), Subtype.val_injective.comp e.symm.injective,
    fun k => hTs (hfin.mem_toFinset.mp (e.symm k).2)⟩

end w035064

open w035064 in
theorem w050198 : w035064 := by
  intro w548996 w922230 w518581 w095606 w416683 F _ E δ f hE w725415
  have hS : ((2 * δ + 1 : ℕ) : ℕ∞) ≤ {t : F | f.w504043 ![t, 1]}.encard := by
    by_contra h
    exact w725415 (w155059 F δ f _ (2 * δ + 1) subset_rfl (not_le.mp h).le)
  obtain ⟨t, ht, w174539⟩ := w156441 hS
  have w021880 : ∀ k, t k ∈ E := fun k => hE _ (w174539 k)
  let x : Fin (2 * δ + 1) → Fin 2 → F := fun k => ![t k, 1]
  have hdist : w693082 x := by
    intro i j hij
    simp only [x, v095923]
    simpa [sub_eq_zero] using ht.ne hij
  choose w hw0 hwy using fun k => w624642 E f hE (w922230 F δ f _ (w174539 k))
  let idx : Fin 2 × Fin (δ + 1) ≃ Fin (2 * (δ + 1)) := finProdFinEquiv
  let A : Matrix (Fin (2 * δ + 1)) (Fin (2 * (δ + 1))) E := fun k j =>
    w098999 (⟨t k, w021880 k⟩ : E) (w k) (idx.symm j)
  let v : Fin (2 * (δ + 1)) → F := fun j => (f.form (idx.symm j).1).coeff (w857647 δ (idx.symm j).2)
  have hmul : ∀ (u : Fin (2 * (δ + 1)) → F) (k : Fin (2 * δ + 1)),
      (A.map (E.subtype : E →+* F)).mulVec u k =
        v095923 (fun e => eval (x k) (w184149 fun i => u (idx (e, i)))) (fun j => (w k j : F)) := by
    intro u k
    rw [show x k = ![t k, 1] from rfl, ← w962681 (t k) _ (fun p => u (idx p))]
    simp only [Matrix.mulVec, dotProduct]
    rw [← idx.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    show E.subtype (w098999 (⟨t k, w021880 k⟩ : E) (w k) (idx.symm (idx p))) * u (idx p) = _
    rw [w746977, Equiv.symm_apply_apply]
    rfl
  have w365652 : ∀ e, (w184149 fun i => v (idx (e, i))) = f.form e := by
    intro e
    simpa [v] using (w071964 (f.homogeneous e)).symm
  have w961853 : v ≠ 0 := by
    intro w573381
    have hz : ∀ e, f.form e = 0 := by
      intro e
      rw [← w365652 e]
      simp [w573381, w184149]
    exact w548996 F δ f ![1, 0] (by simp) (funext fun e => by simp [w247009.lift, hz e])
  have hAv : (A.map (E.subtype : E →+* F)).mulVec v = 0 := by
    funext k
    rw [hmul]
    simp only [w365652]
    exact hwy k
  have w050337 : ∀ u, (A.map (E.subtype : E →+* F)).mulVec u = 0 → ∃ a : F, u = a • v := by
    intro u hu
    let P : Fin 2 → MvPolynomial (Fin 2) F := fun e => w184149 fun i => u (idx (e, i))
    have w595624 : ∀ k, v095923 (fun e => eval (x k) (P e)) (f.lift (x k)) = 0 := by
      intro k
      refine w711690 (hw0 k) ?_ (hwy k)
      rw [← hmul, hu]
      rfl
    have hD : (P 0 * f.form 1 - P 1 * f.form 0).IsHomogeneous (2 * δ) := by
      rw [two_mul]
      exact ((w786461 _).mul (f.homogeneous 1)).sub
        ((w786461 _).mul (f.homogeneous 0))
    have hD0 := w518581 F (2 * δ) _ hD x hdist fun k => by
      simpa [v095923, w247009.lift] using w595624 k
    obtain ⟨a, ha0, w350689⟩ := w095606 F δ f (P 0) (P 1) (w786461 _) (w786461 _)
      (sub_eq_zero.mp hD0)
    have hPe : ∀ e, P e = C a * f.form e := by
      intro e
      fin_cases e
      · exact ha0
      · exact w350689
    refine ⟨a, funext fun j => ?_⟩
    obtain ⟨⟨e, i⟩, rfl⟩ := idx.surjective j
    calc u (idx (e, i)) = (P e).coeff (w857647 δ i) := (w441804 (fun i => u (idx (e, i))) i).symm
      _ = (a • v) (idx (e, i)) := by simp [hPe e, coeff_C_mul, v]
  obtain ⟨c, hc0, hc⟩ := w416683 F E (2 * δ + 1) (2 * (δ + 1)) A v w961853 hAv w050337
  refine ⟨c, hc0, fun e m => ?_⟩
  by_cases hm : (f.form e).coeff m = 0
  · rw [hm, mul_zero]
    exact E.zero_mem
  · obtain ⟨i, rfl⟩ := w854449 (f.homogeneous e) hm
    simpa [v] using hc (idx (e, i))

end w439130.w165611
