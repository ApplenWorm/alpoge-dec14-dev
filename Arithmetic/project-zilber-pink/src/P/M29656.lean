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

theorem w856816 (r i : ℕ) :
    w758406 K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, w758406, Module.Basis.constr_basis]

theorem w879855 {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem w762242 {r : ℕ} (hr : r < q) (i j : ℕ) :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem w011373 {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) :
    (w758406 K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (w758406 K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i => by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, w856816]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), w762242 hr, h]
  exact LinearMap.congr_fun key f

theorem w867021 {r : ℕ} (hr : r < q) (e : ℕ) : v918387 K q r e = w083684 (w758406 K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (w758406 K q r (X ^ (i : ℕ))).coeff j
  rw [w011373 hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem w658762 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  have hq : 0 < q := by omega
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

theorem w346997 {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (w758406 K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm => (w011373 hr f m).trans (hf _ (not_lt.1 fun h' => (h m h').not_ge hm))

theorem w940434 (hq : 0 < q) (r : ℕ) (a f : K[X]) :
    w758406 K q r (expand K q a * f) = a * w758406 K q r f := by
  have key (k i : ℕ) : w758406 K q r (expand K q (X ^ k) * X ^ i) = X ^ k * w758406 K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, w856816, w856816, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 : ∀ i : ℕ, ∀ b, w758406 K q r (expand K q b * X ^ i) = b * w758406 K q r (X ^ i) :=
    fun i b => LinearMap.congr_fun (w879855
      (S := w758406 K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (w758406 K q r (X ^ i)))
      fun k => by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (w879855 (S := w758406 K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ w758406 K q r) fun i => by simpa using h1 i a) f

theorem w521001 (hq : 0 < q) :
    ∑ r : Fin q, w729820 K q r ∘ₗ w758406 K q r = LinearMap.id := by
  refine w879855 fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, w856816, ite_eq_left rfl, w308642, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb => by
      rw [LinearMap.comp_apply, w856816, ite_eq_right fun h => hb (Fin.ext h.symm), map_zero]
  · simp

theorem w289756 {a : w889322 M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, v089970 M.W (v918387 K q r e) x ∈ (a _).1 := by
  change x ∈ (⨅ r : Fin q, (a _).v663963 (v918387 K q r e)).1 ↔ _
  rw [← Finset.inf_univ_eq_iInf, v747052.Sub.w257107, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun r => v747052.Sub.v205885

theorem w002691 (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    w083684 T e e' =
      ∑ r : Fin q, w083684 (T ∘ₗ w729820 K q r) ((e + q - 1 - r) / q) e' * v918387 K q r e := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ w729820 K q r) ∘ₗ w758406 K q r := by
    refine LinearMap.ext fun f => ?_
    simpa using (congrArg T (LinearMap.congr_fun (w521001 (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [w584919]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [w867021 r.2, w117528]
  exact fun i hi => w346997 r.2 (w400986 hi) fun j hj => (w658762 r.2 e j).2 hj

theorem w279342 (hq : 0 < q) {a : w889322 M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (w083684 (T ∘ₗ w729820 K q r) _ e') ≤ B) :
    (a.pull q e).map (w083684 T e e') ≤ B := by
  refine v747052.Sub.v186788.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w002691 hq, w234962]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [w963817]
  exact v747052.Sub.v186788.1 (h r r.2) (v747052.Sub.v501117.2 ⟨_, w289756.1 hx r, rfl⟩)

theorem w868594 {a : w889322 M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (w083684 (w758406 K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  refine v747052.Sub.v186788.2 fun x hx => w289756.2 fun r => ?_
  rw [w867021 r.2]
  exact v747052.Sub.v186788.1 (h r r.2) (v747052.Sub.v501117.2 ⟨x, hx, rfl⟩)

theorem w383456 {a b : w889322 M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) :
    a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => v747052.Sub.v698166 _ (h r r.2)

private theorem w395043 (hq : 0 < q) {a : w889322 M} (h : a.v813164) (u : K[X]) {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (w083684 (w758406 K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine w279342 hq _ fun s hs => ?_
  have hT : (w758406 K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ w729820 K q s =
      LinearMap.mulLeft K (w758406 K q r (u * X ^ s)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, w308642]
    rw [show u * (X ^ s * expand K q f) = expand K q f * (u * X ^ s) by ring,
      w940434 hq, mul_comm]
  rw [hT, ← w756317]
  by_cases w573381 : w758406 K q r (u * X ^ s) = 0
  · rw [w573381, show w165934 (0 : K[X]) _ _ = 0 by funext i j; simp [w165934], v747052.Sub.w679744]
    exact bot_le
  refine w386701 h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 w573381
  rw [← coeff_natDegree, w011373 hr] at hc
  have h1 : q * (w758406 K q r (u * X ^ s)).natDegree + r ≤ N + s := by
    by_contra hlt
    exact hc <| coeff_eq_zero_of_natDegree_lt <|
      (natDegree_mul_le.trans (Nat.add_le_add hN (natDegree_X_pow_le s))).trans_lt (by omega)
  have h2 := Nat.div_mul_le_self (e + q - 1 - s) q
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.mul_comm (w758406 K q r (u * X ^ s)).natDegree]
  omega

theorem w123614 (hq : 0 < q) {a : w889322 M} (h : a.v813164) {u : K[X]} {e e' : ℕ}
    (he : e + u.natDegree ≤ e') : (a.pull q e).map (w165934 u e e') ≤ a.pull q e' := by
  refine w868594 fun r hr => ?_
  rw [w756317, w767228 _ _ _ fun i hi => by
    rw [LinearMap.mulLeft_apply]; exact w069733 le_rfl (w400986 hi) he]
  exact w395043 hq h u hr le_rfl (Nat.div_le_div_right (by omega))

def w053850 (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem w549745 (hq : w053850 K q) {a : w889322 M} (h : a.v795985) (hm : a.v813164) : (a.pull q).v795985 := by
  intro α β e hαβ
  have w190203 := hq.1
  have w745081 : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi => by
      rw [LinearMap.mulLeft_apply]; exact w069733 natDegree_linear_le (w400986 hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine w868594 fun r hr => ?_
    have w713276 : (α ^ q, β ^ q) ≠ 0 := by simpa [w190203.ne'] using hαβ
    rw [← h (α ^ q) (β ^ q) _ w713276, ← v747052.Sub.w122697, w132857, w756317,
      w767228 _ _ _ fun i hi =>
        w346997 hr (w400986 hi) fun j hj => (w658762 hr e j).2 hj]
    have w825371 : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ w758406 K q r =
        (w758406 K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel w190203, hq.2, w940434 w190203]
    rw [w825371, ← w767228 _ _ _ w745081, ← w756317, ← w132857]
    refine le_trans (v747052.Sub.v146988 _ (v747052.Sub.w122697.2 le_rfl))
      (w395043 w190203 hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ w190203]
  · rw [← v747052.Sub.w122697, w132857]
    exact w123614 w190203 hm (by have := natDegree_linear_le (a := α) (b := β); omega)

private theorem w556850 (hq : 0 < q) (p : K × K) (e : ℕ) :
    w781849 p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (w781849 (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * v918387 K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (w658762 hr e _).2 (by omega)
    have hn := (w658762 hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have w926895 : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [w781849, v918387, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, w926895, E2]
    · refine fun j _ hj' => ?_
      simp only [v918387]
      rw [ite_eq_right fun h' => hj' (Fin.ext ((w762242 hr _ _).1 h').2), mul_zero]
    · simp
  · refine fun r _ hr' => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    simp only [v918387]
    rw [ite_eq_right fun h' => hr' (Fin.ext ((w762242 r.2 _ _).1 h').1.symm), mul_zero]
  · simp

theorem w355625 (hq : 0 < q) {a : w889322 M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (w781849 (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (w781849 p e) ≤ S := by
  refine v747052.Sub.v186788.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := v747052.Sub.v501117.1 hy
  rw [w556850 hq, w234962]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [w744018, w963817]
  exact Submodule.smul_mem _ _ (v747052.Sub.v186788.1 (h _) (v747052.Sub.v501117.2 ⟨_, w289756.1 hx r, rfl⟩))

theorem w430700 (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : w881701 g' 0 ^ q = expand K q (w881701 g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    v347674 g' (fun j => A (j / q)) e = w889322.pull q (v347674 g A) e := by
  refine le_antisymm (w868594 fun r hr => ?_) ?_
  · refine w589120 g' hg _ (fun i => i / q) (fun i s h => hA h) fun i hi => ?_
    have hd := Nat.div_add_mod i q
    refine ⟨w758406 K q r (w881701 g' 0 ^ (i % q) * w881701 g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine w346997 hr (e := e - q * (i / q))
        (w069733 (w628479 g' 0 _) (w371739 g' hi) ?_) fun j hj => ?_
      · omega
      · have := (w658762 hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← w940434 hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, v072991]
  · refine v747052.Sub.v186788.2 fun x hx => ?_
    suffices v089970 M.W (w083684 LinearMap.id e e) x ∈ (v347674 g' (fun j => A (j / q)) e).1 by
      rwa [w725033 (K := K), v834731] at this
    rw [w002691 hq, w234962]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [w963817, LinearMap.id_comp]
    refine v747052.Sub.v186788.1 (w589120 g hg' _ (fun j => q * j) (fun j s h => hA ?_)
      fun j hj => ?_) (v747052.Sub.v501117.2 ⟨_, w289756.1 hx r, rfl⟩)
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h)
    · have hn := (w658762 r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have w795580 := Nat.mul_le_mul_right q (w628479 g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (w881701 g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine w069733 (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (w570408 ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [w308642, v072991, map_mul, map_pow (expand K q) (w881701 g 0), ← hl, ← pow_mul]
        ring

end v522024
end w904492
end w357961
