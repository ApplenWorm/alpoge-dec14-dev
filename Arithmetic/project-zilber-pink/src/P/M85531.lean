import P.M07810

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace w581521.w209888.w543396
open Polynomial Filter Finset
variable {d : ℕ}

def w646443 (T : Set (Fin d × Fin d × Fin d)) (π : Equiv.Perm (Fin d)) : Prop := ∀ a b c, (π a, π b, π c) ∈ T ↔ (a, b, c) ∈ T
theorem w427780 (T : Set (Fin d × Fin d × Fin d)) : ∃ (m s : ℕ) (e : Fin d → Fin d → ℕ), 0 < m ∧
    (∀ a b c, (a, b, c) ∈ T → ∀ j, e c j + s = e a j + e b j) ∧ (∀ π, w646443 T π → ∀ a j, e (π a) (π j) = e a j) ∧
    ∀ v : Fin d → ℂ, (∀ a b c, (a, b, c) ∈ T → v a + v b = v c) → ∀ a, ∑ j, e a j * v j = ∑ j, s * v j + m * v a := by
  classical
  let A : Submodule ℚ (Fin d → ℚ) := ⟨⟨⟨{v | ∀ a b c, (a, b, c) ∈ T → v a + v b = v c}, fun p q a b c t => by
    simp only [Pi.add_apply, ← p a b c t, ← q a b c t]; ring⟩, fun _ _ _ _ => add_zero _⟩, fun r v p a b c t => by
      simp only [Pi.smul_apply, ← p a b c t, smul_add]⟩
  obtain ⟨g, hg⟩ := A.subtype.exists_leftInverse_of_injective A.ker_subtype
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin d) (Fin d) ℚ, ∀ a j, M a j = (g (Pi.single j 1)).1 a := ⟨Matrix.of _, fun _ _ => rfl⟩
  have n : ∀ a j, (M.num a j : ℚ) = M.den * M a j := fun a j => by
    rw [← M.num_div_den a j, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 M.den_ne_zero)]
  have n1 : ∀ a b c, (a, b, c) ∈ T → ∀ j, M.num c j = M.num a j + M.num b j := fun a b c t j => Int.cast_injective (α := ℚ) (by
    rw [Int.cast_add, n, n, n, hM, hM, hM, ← (g _).2 a b c t, mul_add])
  have w570428 : ∀ v : Fin d → ℂ, (∀ a b c, (a, b, c) ∈ T → v a + v b = v c) → ∀ a, ∑ j, M.num a j * v j = M.den * v a := fun v h a =>
    sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => by
      have := congrFun (congrArg Subtype.val (LinearMap.congr_fun hg ⟨φ ∘ v, fun a b c t =>
        (map_add φ _ _).symm.trans (congrArg φ (h a b c t))⟩)) a
      change (g (φ ∘ v)).1 a = φ (v a) at this
      rw [pi_eq_sum_univ' (φ ∘ v), map_sum] at this
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, ← hM] at this
      simp only [← zsmul_eq_mul, ← nsmul_eq_mul, map_sub, map_sum, map_zsmul, map_nsmul]
      simp only [zsmul_eq_mul, nsmul_eq_mul, n, ← this, mul_sum, ← sum_sub_distrib]
      exact sum_eq_zero fun j _ => by simp only [Function.comp_apply, smul_eq_mul]; ring)
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin d × Fin d => (∑ π ∈ univ.filter (w646443 T), M.num (π p.1) (π p.2)).natAbs
  obtain ⟨e, he⟩ : ∃ e : Fin d → Fin d → ℕ, ∀ a j, (e a j : ℤ) = s + ∑ π ∈ univ.filter (w646443 T), M.num (π a) (π j) :=
    ⟨fun a j => Int.toNat _, fun a j => Int.toNat_of_nonneg (by have := hs (a, j); dsimp only at this; omega)⟩
  refine ⟨#(univ.filter (w646443 T)) * M.den, s, e, mul_pos (card_pos.2 ⟨1, mem_filter.2 ⟨mem_univ _, fun _ _ _ => Iff.rfl⟩⟩)
    (Nat.pos_of_ne_zero M.den_ne_zero), fun a b c t j => Int.natCast_inj.1 ?_, fun τ t a j => Int.natCast_inj.1 ?_, fun v h a => ?_⟩
  · rw [Nat.cast_add, Nat.cast_add, he, he, he, sum_congr rfl fun π p => n1 _ _ _ (((mem_filter.1 p).2 a b c).2 t) _,
      sum_add_distrib]
    ring
  · rw [he, he]
    refine congrArg _ (sum_equiv (Equiv.mulRight τ) (fun π => ?_) fun _ _ => rfl)
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun p a b c => (p _ _ _).trans (t a b c), fun p => τ.surjective.forall₃.2 fun a b c => (p a b c).trans (t a b c).symm⟩
  · simp only [← Int.cast_natCast (R := ℂ) (e _ _), he, Int.cast_add, Int.cast_natCast, Int.cast_sum, add_mul, sum_add_distrib,
      sum_mul]
    rw [Finset.sum_comm, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine congrArg _ (sum_congr rfl fun π p => ?_)
    have := w570428 (v ∘ π.symm) (fun a b c t => h _ _ _ (((mem_filter.1 p).2 _ _ _).1 (by simpa using t))) (π a)
    rw [← Equiv.sum_comp π] at this
    simpa using this

section
variable {K K' : Type} [CommRing K] [CommRing K'] (r : Fin d → K) (z x : K) (e : Fin d → Fin d → ℕ) (s : ℕ)
def pp (n : Fin d → ℕ) : K := ∏ j, (1 + z * r j) ^ n j
def v387176 (a : Fin d) : K := ∏ b, if b = a then 1 else x - r b
def w857780 : K := ∑ a, pp r z (e a) * (∏ b, if b = a then 1 else v387176 r (r b) b) * v387176 r x a
def w276576 : K := pp r z (fun _ => s) * ∏ a, v387176 r (r a) a
def w521522 : K := w276576 r z s * ∏ a, ∏ b, if a = b then 1 else pp r z (e a) - pp r z (e b)
theorem v182749 (φ : K →+* K') : φ (w857780 r z x e) = w857780 (φ ∘ r) (φ z) (φ x) e ∧ φ (w276576 r z s) = w276576 (φ ∘ r) (φ z) s ∧
    φ (w521522 r z e s) = w521522 (φ ∘ r) (φ z) e s := by
  simp only [w521522, w857780, w276576, pp, v387176, map_sum, map_mul, map_prod, map_pow, map_add, map_sub, map_one, apply_ite φ,
    Function.comp_apply, and_self]
theorem pm (π : Equiv.Perm (Fin d)) (h : ∀ a j, e (π a) (π j) = e a j) :
    w857780 (r ∘ π) z x e = w857780 r z x e ∧ w276576 (r ∘ π) z s = w276576 r z s := by
  have g : ∀ x a, v387176 (r ∘ π) x a = v387176 r x (π a) := fun x a =>
    Fintype.prod_equiv π _ _ fun b => by simp only [π.apply_eq_iff_eq, Function.comp_apply]
  have p : ∀ n n' : Fin d → ℕ, (∀ j, n' (π j) = n j) → pp (r ∘ π) z n = pp r z n' := fun n n' t =>
    Fintype.prod_equiv π _ _ fun j => by rw [t, Function.comp_apply]
  refine ⟨Fintype.sum_equiv π _ _ fun a => ?_, ?_⟩
  · rw [p _ _ (h a), g, ← Equiv.prod_comp π fun b => if b = π a then 1 else v387176 r (r b) b]
    simp only [π.apply_eq_iff_eq, Function.comp_apply, g]
  · rw [w276576, w276576, p _ (fun _ => s) fun _ => rfl, ← Equiv.prod_comp π fun a => v387176 r (r a) a]
    simp only [Function.comp_apply, g]
theorem w745941 (a : Fin d) : w857780 r z (r a) e = pp r z (e a) * ∏ b, v387176 r (r b) b := by
  rw [w857780, Fintype.sum_eq_single a fun b n => mul_eq_zero_of_right _ (prod_eq_zero (mem_univ a) (by rw [if_neg n.symm, sub_self])),
    mul_assoc, ← prod_erase_mul _ _ (mem_univ a), ← prod_erase_mul _ _ (mem_univ a), if_pos rfl, mul_one,
    prod_congr rfl fun b m => if_neg (ne_of_mem_erase m)]
theorem w324956 (n : Fin d → ℕ) : (pp (C ∘ r) X n).coeff 0 = 1 ∧ (pp (C ∘ r) X n).coeff 1 = ∑ j, n j * r j := by
  have k : ∀ (p q : K[X]) a b, p.coeff 0 = 1 ∧ p.coeff 1 = a → q.coeff 0 = 1 ∧ q.coeff 1 = b →
      (p * q).coeff 0 = 1 ∧ (p * q).coeff 1 = a + b := fun p q a b u v => by
    rw [mul_coeff_zero, mul_coeff_one, u.1, u.2, v.1, v.2, one_mul, one_mul, mul_one, add_comm]; exact ⟨rfl, rfl⟩
  rw [pp]
  induction (univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert j t h ih =>
    rw [prod_insert h, sum_insert h]
    refine k _ _ _ _ ?_ ih
    induction n j with
    | zero => simp [coeff_one]
    | succ l w281353 => rw [pow_succ, Nat.cast_succ, add_mul, one_mul]; exact k _ _ _ _ w281353 (by simp [coeff_one])
end

theorem fin {R : Type} [Semiring R] {p : ℕ → R → Prop} (h : ∀ u, ∀ᶠ c in atTop, p c u) (V : R[X]) :
    ∀ᶠ c in atTop, V.natDegree ≤ c ∧ ∀ i, p c (V.coeff i) := by
  refine (eventually_ge_atTop _).and ((((eventually_all_finset V.support).2 fun i _ => h (V.coeff i)).and (h 0)).mono
    fun c a i => ?_)
  by_cases z : V.coeff i = 0
  exacts [z ▸ a.2, a.1 i (mem_support_iff.2 z)]
theorem w236842 (u : MvPolynomial (Fin d) ℤ) : ∀ᶠ c in atTop, ∀ (B : ℕ) (r : Fin d → ℂ), (∀ i, ‖r i‖ ≤ B) →
    ‖MvPolynomial.aeval r u‖ ≤ (B + 2) ^ c := by
  have o : ∀ B : ℕ, (2 : ℝ) ≤ B + 2 := fun B => le_add_of_nonneg_left B.cast_nonneg
  have k : ∀ {p : ℕ → Prop}, (∀ᶠ c in atTop, p (c + 1)) → ∀ᶠ c in atTop, p c := fun h => by
    rw [← map_add_atTop_eq_nat 1]; exact h
  induction u using MvPolynomial.induction_on with
  | C a =>
    exact ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop ‖(a : ℂ)‖).mono fun c h B r _ => by
      simpa using h.trans (pow_le_pow_left₀ zero_le_two (o B) c)
  | add p q a b => exact k ((a.and b).mono fun c h B r t => by
      rw [map_add, pow_succ]
      exact (norm_add_le_of_le (h.1 B r t) (h.2 B r t)).trans ((mul_two _).symm.trans_le
        (mul_le_mul_of_nonneg_left (o B) (by positivity))))
  | mul_X p i a => exact k (a.mono fun c h B r t => by
      rw [map_mul, MvPolynomial.aeval_X, pow_succ, norm_mul]
      exact mul_le_mul (h B r t) ((t i).trans (le_add_of_nonneg_right zero_le_two)) (norm_nonneg _) (by positivity))

def ev (P : ℤ[X][X]) (a : ℂ) : ℂ[X] := (P.map (mapRingHom (Int.castRingHom ℂ))).eval (C a)
def w117227 (c B : ℕ) (p : ℤ[X]) : Prop := p.natDegree ≤ c ∧ ∀ i, |p.coeff i| ≤ ((B + 2) ^ c : ℕ)
structure w854751 (c B : ℕ) (R : Set ℂ) (P : ℤ[X][X]) (q : ℤ[X]) (m z₀ : ℕ) : Prop where
  sz : P.natDegree ≤ c ∧ (∀ k, w117227 c B (P.coeff k)) ∧ w117227 c B q ∧ 0 < m ∧ z₀ ≤ c ∧ q.eval 0 ≠ 0 ∧ q.eval (z₀ : ℤ) ≠ 0
  inj : Set.InjOn (fun a => (ev P a).eval (z₀ : ℂ)) R
  w324956 : ∀ a ∈ R, (ev P a).coeff 0 = q.coeff 0 ∧ (ev P a).coeff 1 = q.coeff 1 + m * q.coeff 0 * a
  zero : 0 ∈ R → ev P 0 = q.map (Int.castRingHom ℂ)
  mul : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R → ev P (a + b) * q.map (Int.castRingHom ℂ) = ev P a * ev P b

set_option maxHeartbeats 800000 in
theorem w781172 (a2 : w810138.F.w410957) (T : Set (Fin d × Fin d × Fin d)) : ∀ᶠ c in atTop, ∀ (B : ℕ) (r : Fin d → ℂ), Function.Injective r →
    (∀ a b c, (a, b, c) ∈ T ↔ r a + r b = r c) → (∀ a, IsIntegral ℤ (r a) ∧ ‖r a‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, ∃ b, r b = σ (r a)) →
    ∃ P q m z₀, w854751 c B (Set.range r) P q m z₀ := by
  obtain ⟨m, s, e, m0, e1, e2, w694113⟩ := w427780 T
  filter_upwards [fin (fin w236842) (w857780 (C ∘ C ∘ MvPolynomial.X) (C X) X e), fin w236842 (w276576 (C ∘ MvPolynomial.X) X s),
    eventually_ge_atTop (w521522 (C ∘ MvPolynomial.X) (X : (MvPolynomial (Fin d) ℤ)[X]) e s).natDegree] with c h1 h2 h3 B r inj hT hr
  let ψ : MvPolynomial (Fin d) ℤ →+* ℂ := (MvPolynomial.aeval r : MvPolynomial (Fin d) ℤ →ₐ[ℤ] ℂ).toRingHom
  have x1 : mapRingHom ψ ∘ C ∘ MvPolynomial.X = C ∘ r := funext fun i => by simp [ψ]
  have u1 := (v182749 (C ∘ C ∘ MvPolynomial.X) (C X) X e s (mapRingHom (mapRingHom ψ))).1
  obtain ⟨-, w780697, w991243⟩ := v182749 (C ∘ MvPolynomial.X) X X e s (mapRingHom ψ)
  rw [show mapRingHom (mapRingHom ψ) ∘ C ∘ C ∘ MvPolynomial.X = C ∘ C ∘ r from funext fun i => by simp [ψ]] at u1
  rw [x1] at w780697 w991243
  simp only [coe_mapRingHom, map_X, map_C] at u1 w780697 w991243
  have w136914 : ∀ σ : ℂ ≃+* ℂ, (w857780 (C ∘ C ∘ r) (C X) X e).map (mapRingHom σ) = w857780 (C ∘ C ∘ r) (C X) X e ∧
      (w276576 (C ∘ r) X s).map σ = w276576 (C ∘ r) X s := fun σ => by
    choose π hπ using fun a => (hr a).2.2 σ
    have k := e2 (.ofBijective π (Finite.injective_iff_bijective.1 fun a b t => inj (σ.injective (by rw [← hπ, t, hπ]))))
      fun a b c => by simp only [hT, Equiv.ofBijective_apply, hπ, ← map_add, σ.injective.eq_iff]
    refine ⟨(v182749 _ _ _ e s (mapRingHom (mapRingHom (σ : ℂ →+* ℂ)))).1.trans (.trans ?_ (pm _ _ _ e s _ k).1),
      (v182749 _ _ X e s (mapRingHom (σ : ℂ →+* ℂ))).2.1.trans (.trans ?_ (pm _ _ X e s _ k).2)⟩ <;>
    · simp only [coe_mapRingHom, map_X, map_C]
      congr 1
      exact funext fun i => by simp [hπ]
  have w398810 : ∀ V : (MvPolynomial (Fin d) ℤ)[X], (∀ σ : ℂ ≃+* ℂ, (V.map ψ).map σ = V.map ψ) →
      ∃ q : ℤ[X], q.map (Int.castRingHom ℂ) = V.map ψ := fun V h => (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => by
    obtain ⟨t, ht⟩ := w240050.w769822.w223935 a2 fun σ => (coeff_map (σ : ℂ →+* ℂ) i).symm.trans (congrArg (·.coeff i) (h σ))
    have : IsIntegral ℤ (algebraMap ℚ ℂ t) := by
      rw [show algebraMap ℚ ℂ t = _ from ht.trans (coeff_map ψ i)]
      exact Algebra.adjoin_le (S := integralClosure ℤ ℂ) (Set.range_subset_iff.2 fun a => (hr a).1) (by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨V.coeff i, rfl⟩)
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 this)
    exact ⟨y, (Rat.cast_intCast y).symm.trans ht⟩)
  have sz : ∀ (V : (MvPolynomial (Fin d) ℤ)[X]) (q : ℤ[X]), q.map (Int.castRingHom ℂ) = V.map ψ → (V.natDegree ≤ c ∧ ∀ i (B : ℕ)
      (r : Fin d → ℂ), (∀ i, ‖r i‖ ≤ B) → ‖MvPolynomial.aeval r (V.coeff i)‖ ≤ (B + 2) ^ c) → w117227 c B q := fun V q t h =>
    ⟨(natDegree_map_eq_of_injective Int.cast_injective q).symm.trans_le (t ▸ natDegree_map_le.trans h.1), fun i => by
      have := h.2 i B r fun a => (hr a).2.1
      rw [show MvPolynomial.aeval r (V.coeff i) = (q.coeff i : ℂ) from (coeff_map ψ i).symm.trans (t ▸ coeff_map _ i),
        Complex.norm_intCast] at this
      exact_mod_cast this⟩
  obtain ⟨q, hq⟩ := w398810 _ fun σ => w780697.symm ▸ (w136914 σ).2
  obtain ⟨P, hP⟩ := (mem_lifts (f := mapRingHom (Int.castRingHom ℂ)) _).1 ((lifts_iff_coeff_lifts _).2 fun k => by
    have := fun σ => congrArg (·.coeff k) (w136914 σ).1
    simp only [← u1, coeff_map, coe_mapRingHom] at this
    exact (w398810 _ this).imp fun _ t => t.trans (coeff_map (mapRingHom ψ) k).symm)
  obtain ⟨Δ, d0, hΔ⟩ : ∃ Δ : ℂ, Δ ≠ 0 ∧ ∏ b, v387176 (C ∘ r) (C (r b)) b = C Δ := ⟨∏ b, v387176 r (r b) b, prod_ne_zero_iff.2 fun b _ =>
    prod_ne_zero_iff.2 fun a _ => by split_ifs with t; exacts [one_ne_zero, sub_ne_zero.2 (inj.ne (Ne.symm t))], by
      simp [v387176, apply_ite C]⟩
  have p1 : ∀ a, ev P (r a) = pp (C ∘ r) X (e a) * C Δ := fun a => by
    have := (v182749 (C ∘ C ∘ r) (C X) X e s (evalRingHom (C (r a)))).1
    rw [show evalRingHom (C (r a)) ∘ C ∘ C ∘ r = C ∘ r from funext fun i => by simp] at this
    simp only [coe_evalRingHom, eval_C, eval_X] at this
    rw [ev, hP, u1, this, ← hΔ]
    exact w745941 (C ∘ r) X e a
  have p2 : w276576 (C ∘ r) X s = pp (C ∘ r) X (fun _ => s) * C Δ := congrArg _ hΔ
  have w087246 := fun i => (coeff_map _ i).symm.trans (congrArg (·.coeff i) (hq.trans (w780697.trans p2)))
  simp only [eq_intCast, coeff_mul_C] at w087246
  have q0 : (q.coeff 0 : ℂ) = Δ := by rw [w087246, (w324956 r _).1, one_mul]
  have w033666 := w694113 r fun a b c => (hT a b c).1
  obtain ⟨z, hz⟩ : ∃ z : Fin (c + 1), (w521522 (C ∘ r) X e s).eval ((z : ℕ) : ℂ) ≠ 0 := not_forall.1 fun h => mul_ne_zero (fun t => d0 (by
      rw [← q0, ← eq_intCast (Int.castRingHom ℂ), ← coeff_map, hq, w780697, t, coeff_zero])) (prod_ne_zero_iff.2 fun a _ =>
      prod_ne_zero_iff.2 fun b _ => by
        split_ifs with t
        · exact one_ne_zero
        have := fun k : pp (C ∘ r) X (e a) = _ => (w324956 r (e a)).2.symm.trans ((congrArg (·.coeff 1) k).trans (w324956 r (e b)).2)
        rw [w033666, w033666] at this
        exact sub_ne_zero.2 fun k => t (inj (mul_left_cancel₀ (Nat.cast_ne_zero.2 m0.ne') (add_left_cancel (this k)))))
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (w521522 (C ∘ r) X e s) (Nat.cast_injective.comp Fin.val_injective) h (by
      rw [Fintype.card_fin, ← w991243]; exact Nat.lt_succ_of_le (natDegree_map_le.trans h3)))
  simp only [w521522, eval_mul, eval_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hz
  refine ⟨P, q, m, z, ⟨(natDegree_map_eq_of_injective (map_injective _ Int.cast_injective) P).symm.trans_le
    (hP ▸ natDegree_map_le.trans h1.1), fun k => sz _ _ ((coeff_map (mapRingHom _) k).symm.trans (hP ▸ coeff_map _ k)) (h1.2 k),
    sz _ _ hq h2, m0, z.is_le, fun t => d0 (by rw [← q0, coeff_zero_eq_eval_zero, t, Int.cast_zero]), fun t => hz.1 (by
      rw [← w780697, ← hq, eval_natCast_map, t, map_zero])⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
    simp only [p1, eval_mul, eval_C] at t
    refine congrArg r (by_contra fun n => hz.2 a (mem_univ a) b (mem_univ b) ?_)
    rw [if_neg n, eval_sub, mul_right_cancel₀ d0 t, sub_self]
  · rintro _ ⟨a, rfl⟩
    simp only [p1, coeff_mul_C, w087246, w324956, w033666, true_and]
    ring
  · rintro ⟨a, t⟩
    rw [← t, p1, hq, w780697, p2, show e a = fun _ => s from funext fun j =>
      (add_left_cancel (e1 a a a ((hT a a a).2 (by rw [t, add_zero])) j)).symm]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨l, t⟩
    rw [← t, p1, p1, p1, hq, w780697, p2, mul_mul_mul_comm, mul_mul_mul_comm (pp _ _ (e a))]
    simp only [pp, ← prod_mul_distrib, ← pow_add, e1 a b l ((hT a b l).2 t.symm)]

theorem w937140 (a2 : w810138.F.w410957) (n : ℕ) : ∃ c, ∀ (R : Set ℂ) (B : ℕ), R.Finite → R.ncard ≤ n →
    (∀ a ∈ R, IsIntegral ℤ a ∧ ‖a‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, σ a ∈ R) → ∃ P q m z₀, w854751 c B R P q m z₀ := by
  obtain ⟨c, h⟩ := ((eventually_all_finite (Set.finite_Iic n)).2 fun d _ => eventually_all.2 (w781172 (d := d) a2)).exists
  refine ⟨c, fun R B f l k => ?_⟩
  obtain ⟨d, r, i, rfl⟩ := f.fin_param
  exact h d (by rwa [Set.ncard_range_of_injective i, Nat.card_fin] at l) {t | r t.1 + r t.2.1 = r t.2.2} B r i
    (fun _ _ _ => Iff.rfl) fun a => k _ ⟨a, rfl⟩

end w581521.w209888.w543396
