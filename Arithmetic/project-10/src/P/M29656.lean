module

public import P.M56262

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961
namespace w904492
namespace v522024
variable {K : Type} [Field K] {M : w322504.{0} K} {q : ℕ}

def w758406 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def w729820 (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem w308642 (r : ℕ) (f : K[X]) : w729820 K q r f = X ^ r * expand K q f := rfl

theorem w856816 (r i : ℕ) : w758406 K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have := (basisMonomials K).constr_basis K (fun i => if i % q = r then (X : K[X]) ^ (i / q) else 0) i
  simpa only [w758406, coe_basisMonomials, monomial_one_right_eq_X_pow] using this

theorem w879855 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by simpa only [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem w762242 {r : ℕ} (hr : r < q) (i j : ℕ) : i = q * j + r ↔ i % q = r ∧ j = i / q := by
  constructor
  · rintro rfl
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr]
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact (Nat.div_add_mod i q).symm

theorem w011373 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) : (w758406 K q r f).coeff j = f.coeff (q * j + r) := by
  have : lcoeff K j ∘ₗ w758406 K q r = lcoeff K (q * j + r) := (basisMonomials K).ext fun i => by
    simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply, lcoeff_apply, w856816,
      coeff_X_pow, eq_comm (a := q * j + r), w762242 hr]
    split_ifs with h <;> simp_all [coeff_X_pow]
  exact LinearMap.congr_fun this f

theorem w867021 {r : ℕ} (hr : r < q) (e : ℕ) : v918387 K q r e = w083684 (w758406 K q r) e _ := by
  ext j i
  simp [v918387, w083684, w011373 hr, coeff_X_pow, eq_comm]

theorem w658762 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega), add_mul, mul_comm j q]
  omega

theorem w346997 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e) (h : ∀ j, q * j + r < e → j < e') :
    (w758406 K q r f).degree < e' :=
  (degree_lt_iff_coeff_zero _ _).2 fun j hj => by
    rw [w011373 hr]
    exact (degree_lt_iff_coeff_zero _ _).1 hf _ (not_lt.1 fun h' => (h j h').not_ge hj)

theorem w940434 (hq : 0 < q) (r : ℕ) (a f : K[X]) : w758406 K q r (expand K q a * f) = a * w758406 K q r f := by
  induction a using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, add_mul, ha, hb]
  | monomial n c =>
    have : w758406 K q r ∘ₗ LinearMap.mulLeft K (X ^ (q * n)) = LinearMap.mulLeft K (X ^ n) ∘ₗ w758406 K q r :=
      w879855 fun i => by
        simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, w856816, Nat.mul_add_mod,
          Nat.mul_add_div hq, mul_ite, mul_zero]
    have := LinearMap.congr_fun this f
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
    rw [← C_mul_X_pow_eq_monomial, map_mul (expand K q), map_pow (expand K q), expand_C, expand_X,
      ← pow_mul, mul_assoc, mul_assoc, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, this]

theorem w521001 (hq : 0 < q) : ∑ r : Fin q, w729820 K q r ∘ₗ w758406 K q r = LinearMap.id :=
  w879855 fun i => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩ (fun r _ h => ?_) (by simp)]
    · simp [w856816, w308642, ← pow_mul, ← pow_add, Nat.mod_add_div]
    · rw [LinearMap.comp_apply, w856816, ite_eq_right fun h' => h (Fin.ext h'.symm), map_zero]

theorem w289756 {a : w889322 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, v089970 M.W (v918387 K q r e) x ∈ (a _).1 := by
  refine ⟨fun h r => (iInf_le (fun r : Fin q => (a _).v663963 (v918387 K q r e)) r :) h, fun h => ?_⟩
  rw [w889322.pull, ← Finset.inf_univ_eq_iInf]
  exact (v747052.Sub.w257107 _ _).ge (Submodule.mem_finsetInf.2 fun r _ => h r)

theorem w002691 (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    w083684 T e e' = ∑ r : Fin q, w083684 (T ∘ₗ w729820 K q r) ((e + q - 1 - r) / q) e' * v918387 K q r e := by
  have : T = ∑ r : Fin q, (T ∘ₗ w729820 K q r) ∘ₗ w758406 K q r := LinearMap.ext fun f => by
    conv_lhs => rw [← LinearMap.id_apply (R := K) f, ← w521001 hq, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]; rfl
  conv_lhs => rw [this, w584919]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [w867021 r.2, w117528 _ _ _ fun i hi => w346997 r.2 (w400986 hi) fun j => (w658762 r.2 e j).2]

theorem w279342 (hq : 0 < q) {a : w889322 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (w083684 (T ∘ₗ w729820 K q r) _ e') ≤ B) :
    (a.pull q e).map (w083684 T e e') ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [w002691 hq, w234962]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [w963817]
  exact h r r.2 ⟨_, w289756.1 hx r, rfl⟩

theorem w868594 {a : w889322 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (w083684 (w758406 K q r) e _) ≤ a ((e + q - 1 - r) / q)) : B ≤ a.pull q e :=
  le_iInf fun r => by rw [w867021 r.2]; exact v747052.Sub.w122697.1 (h r r.2)

theorem w383456 {a b : w889322 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) : a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => v747052.Sub.v698166 _ (h r r.2)

theorem w123614 (hq : 0 < q) {a : w889322 M} (h : a.v813164) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a.pull q e).map (w165934 u e e') ≤ a.pull q e' := by
  refine w868594 fun r hr => ?_
  rw [w756317, w767228 _ _ _ fun i hi => w069733 le_rfl (w400986 hi) he]
  refine w279342 hq _ fun s hs => ?_
  have op : (w758406 K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ w729820 K q s =
      LinearMap.mulLeft K (w758406 K q r (u * X ^ s)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, w308642]
    rw [← mul_assoc, mul_comm, w940434 hq, mul_comm]
  rw [op, ← w756317]
  rcases eq_or_ne (w758406 K q r (u * X ^ s)) 0 with h0 | h0
  · rintro _ ⟨x, -, rfl⟩
    rw [h0, show w165934 (0 : K[X]) _ _ = 0 by ext; simp [w165934], w237600]
    exact zero_mem _
  obtain ⟨n, hn⟩ : ∃ n, n = (e + q - 1 - s) / q := ⟨_, rfl⟩
  rcases n with _ | n
  · rw [← hn]
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  refine w386701 h ?_
  have h₁ : q * n + s < e := (w658762 hs e n).1 (by omega)
  have h₂ : q * (w758406 K q r (u * X ^ s)).natDegree + r ≤ u.natDegree + s := by
    have := leadingCoeff_ne_zero.2 h0
    rw [leadingCoeff, w011373 hr] at this
    exact (le_natDegree_of_ne_zero this).trans (natDegree_mul_le.trans (by simp))
  have := (w658762 hr e' (n + (w758406 K q r (u * X ^ s)).natDegree)).2 (by rw [mul_add]; omega)
  omega

def w053850 (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem w549745 (hq : w053850 K q) {a : w889322 M} (h : a.v795985) (hm : a.v813164) : (a.pull q).v795985 := by
  intro α β e w713276
  rw [w132857]
  refine le_antisymm (w868594 fun r hr => ?_)
    (v747052.Sub.w122697.1 (w123614 hq.1 hm (Nat.add_le_add_left natDegree_linear_le e)))
  have hne' : (α ^ q, β ^ q) ≠ 0 := fun h0 => w713276 (by
    rw [Prod.ext_iff] at h0 ⊢
    exact ⟨pow_eq_zero_iff hq.1.ne' |>.1 h0.1, pow_eq_zero_iff hq.1.ne' |>.1 h0.2⟩)
  have idx : (e + q - 1 - r) / q + 1 = (e + q + q - 1 - r) / q := by
    rw [show e + q + q - 1 - r = e + q - 1 - r + q by omega, Nat.add_div_right _ hq.1]
  have lin : (C α * X + C β).natDegree ≤ 1 := natDegree_linear_le
  rw [← h _ _ _ hne', ← v747052.Sub.w122697, w132857, w756317 (C (α ^ q) * X + C (β ^ q)), idx,
    w767228 _ _ _ fun i hi => w346997 hr (w400986 hi) fun j => (w658762 hr e j).2]
  have op : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ w758406 K q r =
      w758406 K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1) * (C α * X + C β)) := LinearMap.ext fun f => by
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← pow_succ, Nat.sub_add_cancel hq.1, hq.2, w940434 hq.1]
  have deg : ((C α * X + C β) ^ (q - 1)).natDegree ≤ q - 1 := by simpa using natDegree_pow_le_of_le (q - 1) lin
  have w985445 := natDegree_mul_le (p := (C α * X + C β) ^ (q - 1)) (q := C α * X + C β)
  rw [op, ← w767228 _ _ _ fun i hi => w069733 le_rfl (w400986 hi) (show _ ≤ e + q by omega), ← w756317,
    ← w015299 _ _ (e' := e + 1) _ (by omega), ← w867021 hr, v747052.Sub.w122697]
  refine le_trans ?_ (iInf_le (fun r : Fin q => (a _).v663963 (v918387 K q r (e + q))) ⟨r, hr⟩)
  exact (v747052.Sub.v146988 _ (v747052.Sub.w122697.2 le_rfl)).trans (w123614 hq.1 hm (by omega))

theorem w355625 (hq : 0 < q) {a : w889322 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (w781849 (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (w781849 p e) ≤ S := by
  have : w781849 p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (w781849 (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * v918387 K q r e) := by
    ext _ i
    have hr := Nat.mod_lt i hq
    have hi := (Nat.div_add_mod i q).symm
    have hj := (w658762 hr e (i / q)).2 (hi ▸ i.2)
    rw [Matrix.sum_apply, Finset.sum_eq_single ⟨i % q, hr⟩ (fun r _ h => ?_) (by simp), Matrix.smul_apply,
      Matrix.mul_apply, Finset.sum_eq_single ⟨i / q, hj⟩ (fun j _ h => ?_) (by simp)]
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hj
      have := (w658762 hr e (i / q + n)).1 (by omega)
      simp only [w781849, v918387, ← hi, ite_true, mul_one, smul_eq_mul, ← pow_mul, hn]
      rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
      rw [mul_add] at this
      congr 2
      · omega
      · rw [show (i : ℕ) / q + n + 1 - 1 - i / q = n by omega, Nat.add_sub_cancel, mul_add]; omega
    · rw [v918387, ite_eq_right fun h' => h (Fin.ext ((w762242 hr _ _).1 h').2), mul_zero]
    · rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
      rw [v918387, ite_eq_right fun h' => h (Fin.ext ((w762242 r.2 _ _).1 h').1.symm), mul_zero]
  rintro _ ⟨x, hx, rfl⟩
  rw [this, w234962]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [w744018, w963817]
  exact Submodule.smul_mem _ _ (h _ ⟨_, w289756.1 hx r, rfl⟩)

theorem w430700 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    (hl : w881701 g' 0 ^ q = expand K q (w881701 g 0)) {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) :
    v347674 g' (fun j => A (j / q)) e = w889322.pull q (v347674 g A) e := by
  refine le_antisymm (w868594 fun r hr => ?_) ?_
  · refine w589120 g' hg _ (· / q) (fun i s h => hA h) fun i hi => ?_
    have hi' := Nat.div_add_mod i q
    refine ⟨w758406 K q r (w881701 g' 0 ^ (i % q) * w881701 g' 1 ^ (e - 1 - i)),
      w346997 hr (w069733 (w628479 g' 0 _) (w371739 g' hi) le_rfl) fun j hj => ?_, ?_⟩
    · have := (w658762 hr e (j + i / q)).2 (by rw [mul_add]; omega)
      omega
    · rw [← w940434 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hi', v072991]
  · rw [← v747052.Sub.v117787 (w889322.pull q (v347674 g A) e), ← w725033]
    refine w279342 hq _ fun r hr => ?_
    refine w589120 g hg' _ (q * ·) (fun i s h => hA ((Nat.le_div_iff_mul_le hq).2 (by rwa [mul_comm])))
      fun i hi => ⟨X ^ r * expand K q (w881701 g 1 ^ ((e + q - 1 - r) / q - 1 - i)), w570408 ?_, ?_⟩
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hi
      have h₁ := (w658762 hr e (i + n)).1 (by omega)
      have h₂ := Nat.mul_le_mul_right q (w628479 g 1 n)
      rw [show (e + q - 1 - r) / q - 1 - i = n by omega]
      refine natDegree_mul_le.trans_lt ?_
      rw [natDegree_X_pow, natDegree_expand, mul_add] at *
      rw [mul_comm n q] at h₂
      omega
    · rw [LinearMap.id_comp, w308642, v072991, map_mul, map_pow, ← hl, pow_mul]
      ring

end v522024
end w904492
end w357961
