import Mathlib
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w442963
open MvPowerSeries Finsupp

section w214205
variable {B : Type} [CommRing B] {I : Ideal B}
theorem v750018 (h : IsAdicComplete I B) {x : B} (hx : ∀ k, x ∈ I ^ k) : x = 0 :=
  IsHausdorff.haus h.toIsHausdorff x fun k => by rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact hx k
theorem prec' (h : IsAdicComplete I B) (f : ℕ → B) (hf : ∀ {m n}, m ≤ n → f m - f n ∈ I ^ m) : ∃ L, ∀ n, f n - L ∈ I ^ n := by
  simpa only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using IsPrecomplete.prec h.toIsPrecomplete (f := f) fun h => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact hf h
theorem v950826 (h : IsAdicComplete I B) (f : ℕ → B) (hf : ∀ n, f n - f (n + 1) ∈ I ^ n) : ∃ L, ∀ n, f n - L ∈ I ^ n :=
  prec' h f fun {m n} e => by
    induction n, e using Nat.le_induction with
    | base => simp
    | succ n e ih => simpa using add_mem ih (Ideal.pow_le_pow_right e (hf n))
theorem w968583 (h : IsAdicComplete I B) {ι : Type} (T : (ι → B) → ι → B)
    (hT : ∀ k u v, (∀ c, u c - v c ∈ I ^ k) → ∀ c, T u c - T v c ∈ I ^ (k + 1)) : ∃ u, T u = u := by
  have a : ∀ n c, T^[n] 0 c - T^[n + 1] 0 c ∈ I ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply' T (n + 1), Function.iterate_succ_apply' T n] at *; exact hT _ _ _ ih
  choose L hL using fun c => v950826 h (fun n => T^[n] 0 c) fun n => a n c
  refine ⟨L, funext fun c => sub_eq_zero.1 (v750018 h fun k => Ideal.pow_le_pow_right k.le_succ ?_)⟩
  have := sub_mem (hL c (k + 1)) (hT k _ L (fun c => hL c k) c)
  rwa [Function.iterate_succ_apply', sub_sub_sub_cancel_left] at this
theorem w015248 {B' : Type} [CommRing B'] {I' : Ideal B'} {f : B →+* B'} (h : I ≤ I'.comap f) {k : ℕ} {x : B}
    (hx : x ∈ I ^ k) : f x ∈ I' ^ k := Ideal.le_comap_pow f k (Ideal.pow_right_mono h k hx)
theorem w657277 {k : ℕ} {a x : B} (ha : a ∈ I) (hx : x ∈ I ^ k) : a * x ∈ I ^ (k + 1) := by
  rw [pow_succ']; exact Ideal.mul_mem_mul ha hx
end w214205

variable {σ A B : Type} [CommRing A] [CommRing B]

theorem w997554 (u : (σ →₀ ℕ) → A) : ∃ g : MvPowerSeries σ A, ∀ d, coeff d g = u d := ⟨u, fun _ => rfl⟩

theorem w163696 {P : Ideal A} (h : IsAdicComplete P A) {I : Ideal (MvPowerSeries σ A)} (w : (σ →₀ ℕ) → ℕ)
    (hI : ∀ k f, f ∈ I ^ k ↔ ∀ d, coeff d f ∈ P ^ (k - w d)) : IsAdicComplete I (MvPowerSeries σ A) where
  haus' x hx := by
    simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, hI] at hx
    ext d
    exact v750018 h fun k => by simpa using hx (k + w d) d
  prec' f hf := by
    simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hI, map_sub] at hf ⊢
    choose L hL using fun d => prec' h (fun n => coeff d (f (n + w d))) fun {m n} e => by
      simpa using hf (Nat.add_le_add_right e (w d)) d
    refine ⟨L, fun n d => ?_⟩
    rcases le_total n (w d) with e | e
    · simp [Nat.sub_eq_zero_of_le e]
    · have := hL d (n - w d)
      rwa [Nat.sub_add_cancel e] at this

theorem w792767 {a : A} {f : MvPowerSeries σ A} : C a ∣ f ↔ ∀ d, a ∣ coeff d f := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨g, rfl⟩ d
    rw [coeff_C_mul]; exact dvd_mul_right _ _
  · choose g hg using h
    obtain ⟨g', e⟩ := w997554 g
    exact ⟨g', MvPowerSeries.ext fun d => by rw [coeff_C_mul, e]; exact hg d⟩

theorem w434653 {a : A} (h : IsRegular a) : IsRegular (C a : MvPowerSeries σ A) :=
  (Commute.isRegular_iff (Commute.all _)).2 fun f g e => MvPowerSeries.ext fun d => h.left (by
    simpa only [coeff_C_mul] using congrArg (coeff d) e)

theorem w998815 {a : A} (h : IsAdicComplete (Ideal.span {a}) A) :
    IsAdicComplete (Ideal.span {(C a : MvPowerSeries σ A)}) (MvPowerSeries σ A) :=
  w163696 h (fun _ => 0) fun k f => by
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow, w792767, Nat.sub_zero]

variable (σ A) in
abbrev w165267 : Ideal (MvPowerSeries σ A) := Ideal.span (Set.range X)
theorem w598701 (i : σ) : (X i : MvPowerSeries σ A) ∈ w165267 σ A := Ideal.subset_span ⟨i, rfl⟩

variable [Fintype σ]

theorem v989340 (f : MvPowerSeries σ A) : ∃ g : σ → MvPowerSeries σ A, f = C (constantCoeff f) + ∑ i, X i * g i ∧
    ∀ i e, coeff e (g i) = 0 ∨ coeff e (g i) = coeff (e + single i 1) f := by
  classical
  have : ∀ d : σ →₀ ℕ, ∃ o : Option σ, ∀ h : d ≠ 0, ∃ i, o = some i ∧ single i 1 ≤ d := fun d => by
    by_cases h : d = 0
    · exact ⟨none, fun h' => absurd h h'⟩
    · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 h
      exact ⟨some i, fun _ => ⟨i, rfl, single_le_iff.2 (Nat.pos_of_ne_zero hi)⟩⟩
  choose o ho using this
  let g : σ → MvPowerSeries σ A := fun i e => if o (e + single i 1) = some i then coeff (e + single i 1) f else 0
  have hg : ∀ i e, coeff e (g i) = if o (e + single i 1) = some i then coeff (e + single i 1) f else 0 := fun _ _ => rfl
  refine ⟨g, MvPowerSeries.ext fun d => ?_, fun i e => by rw [hg]; split_ifs <;> simp⟩
  by_cases h : d = 0
  · subst h; simp
  obtain ⟨i, h1, h2⟩ := ho d h
  rw [map_add, coeff_C, if_neg h, zero_add, map_sum, Finset.sum_eq_single i]
  · rw [X_def, coeff_monomial_mul, if_pos h2, one_mul, hg, tsub_add_cancel_of_le h2, if_pos h1]
  · intro j _ hj
    rw [X_def, coeff_monomial_mul]
    split_ifs with h3
    · rw [hg, tsub_add_cancel_of_le h3, h1, if_neg fun e => hj (Option.some.inj e).symm, mul_zero]
    · rfl
  · simp

theorem v998217 (P : Ideal A) (k : ℕ) (f : MvPowerSeries σ A) :
    f ∈ (P.map C ⊔ w165267 σ A) ^ k ↔ ∀ d, coeff d f ∈ P ^ (k - degree d) := by
  classical
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h
      rw [pow_succ'] at h
      refine Submodule.mul_induction_on h (fun a ha b hb d => ?_) fun a b ha hb d => by rw [map_add]; exact add_mem (ha d) (hb d)
      have h0 : constantCoeff a ∈ P := (show P.map C ⊔ w165267 σ A ≤ P.comap constantCoeff from sup_le
        (Ideal.map_le_iff_le_comap.2 fun c hc => by simpa using hc)
        (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simp))) ha
      rw [coeff_mul]
      refine sum_mem fun z hz => ?_
      have e := congrArg degree (Finset.HasAntidiagonal.mem_antidiagonal.1 hz)
      rw [map_add] at e
      by_cases h1 : z.1 = 0
      · rw [h1, map_zero] at e
        rw [h1]
        exact Ideal.pow_le_pow_right (by omega) (w657277 h0 ((ih b).1 hb z.2))
      · have := mt (degree_eq_zero_iff _).1 h1
        exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) ((ih b).1 hb z.2))
    · intro h
      obtain ⟨g, e, hg⟩ := v989340 f
      rw [e]
      refine add_mem (w015248 (Ideal.map_le_iff_le_comap.1 le_sup_left) (by simpa using h 0))
        (sum_mem fun i _ => w657277 (Ideal.mem_sup_right (w598701 i)) ((ih _).2 fun d => ?_))
      rcases hg i d with e | e <;> rw [e]
      · exact zero_mem _
      · have := h (d + single i 1)
        rwa [map_add, degree_single, Nat.add_sub_add_right] at this

theorem w469408 {P : Ideal A} (h : IsAdicComplete P A) :
    IsAdicComplete (P.map C ⊔ w165267 σ A) (MvPowerSeries σ A) := w163696 h degree (v998217 P)

theorem w054314 {a : A} (h : IsRegular a) {k : ℕ} {f : MvPowerSeries σ A} (hf : C a * f ∈ w165267 σ A ^ k) : f ∈ w165267 σ A ^ k := by
  have := v998217 (σ := σ) (⊥ : Ideal A) k
  rw [Ideal.map_bot, bot_sup_eq] at this
  rw [this] at hf ⊢
  intro d
  have := hf d
  generalize k - degree d = j at this ⊢
  rcases j with _ | j
  · simp
  · rw [← Ideal.zero_eq_bot, zero_pow j.succ_ne_zero, Ideal.zero_eq_bot, Ideal.mem_bot] at this ⊢
    exact h.left (by simpa [coeff_C_mul] using this)

theorem w684590 {I : Ideal B} (h : IsAdicComplete I B) (T : MvPowerSeries σ A →+ B) (τ : σ → B) (hτ : ∀ i, τ i ∈ I)
    (h0 : ∀ c, T (C c) = 0) (h1 : ∀ i g, T (X i * g) = τ i * T g) (f) : T f = 0 := by
  refine v750018 h fun k => ?_
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    obtain ⟨g, e, -⟩ := v989340 f
    rw [e, map_add, h0, zero_add, map_sum]
    exact sum_mem fun i _ => by rw [h1]; exact w657277 (hτ i) (ih _)

theorem v849161 {I : Ideal B} (h : IsAdicComplete I B) {f g : MvPowerSeries σ A →+* B} (hI : ∀ i, f (X i) ∈ I)
    (h0 : ∀ c, f (C c) = g (C c)) (h1 : ∀ i, f (X i) = g (X i)) : f = g :=
  RingHom.ext fun x => sub_eq_zero.1 (w684590 h (f.toAddMonoidHom - g.toAddMonoidHom) _ hI (fun c => sub_eq_zero.2 (h0 c))
    (fun i y => show f _ - g _ = _ * (f _ - g _) by rw [map_mul, map_mul, ← h1, mul_sub]) x)

theorem w380268 {I : Ideal B} (h : IsAdicComplete I B) (j : A →+* B) (τ : σ → B) (hτ : ∀ i, τ i ∈ I) :
    ∃ f : MvPowerSeries σ A →+* B, (∀ c, f (C c) = j c) ∧ ∀ i, f (X i) = τ i := by
  let e := MvPolynomial.eval₂Hom j τ
  have he : ∀ n, MvPolynomial.idealOfVars σ A ^ n ≤ (I ^ n).comap e := fun n x hx =>
    w015248 (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; simpa [e] using hτ i)) hx
  let F : ∀ n, MvPowerSeries σ A →+* B ⧸ I ^ n := fun n =>
    (Ideal.quotientMap (I ^ n) e (he n)).comp (truncTotalAlgHom σ A n).toRingHom
  let f := IsAdicComplete.liftRingHom I F fun {m n} hle => RingHom.ext fun x => by
    show Ideal.Quotient.mk (I ^ m) (e (truncTotal n x)) = Ideal.Quotient.mk (I ^ m) (e (truncTotal m x))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact he m (truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl x)
  have hf : ∀ q : MvPolynomial σ A, f q = e q := fun q => sub_eq_zero.1 (v750018 h fun k => Ideal.Quotient.eq.1
    ((IsAdicComplete.mk_liftRingHom I F _ k _).trans (by
      have := congrArg (Ideal.quotientMap (I ^ k) e (he k)) ((truncTotalAlgHom σ A k).commutes q)
      rwa [MvPowerSeries.algebraMap_apply', Algebra.algebraMap_self, MvPowerSeries.map_id] at this)))
  exact ⟨f, fun c => by simpa [e] using hf (.C c), fun i => by simpa [e] using hf (.X i)⟩

theorem v113546 {I : Ideal B} (h : IsAdicComplete I B) (φ : MvPowerSeries σ A →+* B) (hI : ∀ i, φ (X i) ∈ I)
    (d : Derivation ℤ B B) (h0 : ∀ c, d (φ (C c)) = 0) (f) : d (φ f) = ∑ i, d (φ (X i)) * φ (pderiv i f) := by
  classical
  refine sub_eq_zero.1 (w684590 h (AddMonoidHom.mk' (fun f => d (φ f) - ∑ i, d (φ (X i)) * φ (pderiv i f)) fun a b => by
    simp only [map_add, mul_add, Finset.sum_add_distrib]; ring) _ hI (fun c => by simp [h0]) (fun j g => ?_) f)
  simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, mul_add, Finset.sum_add_distrib,
    mul_sub, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite φ, map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_left_comm (φ (X j))]
  ring

theorem w321445 (i j : σ) (f : MvPowerSeries σ A) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  ext d
  by_cases h : i = j
  · rw [h]
  simp only [coeff_pderiv, add_right_comm d (single i 1), Finsupp.add_apply, single_eq_of_ne h, single_eq_of_ne' h, add_zero]
  ring

theorem w445226 [DecidableEq σ] {p : ℕ} (hp : p ≠ 0) (f : MvPowerSeries σ A) : ∃ g : (σ → Fin p) → MvPowerSeries σ A,
    f = ∑ e, (∏ i, X i ^ (e i : ℕ)) * expand p hp (g e) := by
  let u : (σ → Fin p) → σ →₀ ℕ := fun e => equivFunOnFinite.symm fun i => e i
  have hu : ∀ e, (∏ i, X i ^ (e i : ℕ) : MvPowerSeries σ A) = monomial (u e) 1 := fun e => by
    rw [monomial_one_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
  choose g hg using fun e => w997554 fun d => coeff (u e + p • d) f
  refine ⟨g, MvPowerSeries.ext fun d => ?_⟩
  simp only [hu, map_sum, coeff_monomial_mul, one_mul]
  let e₀ : σ → Fin p := fun i => ⟨d i % p, Nat.mod_lt _ (Nat.pos_of_ne_zero hp)⟩
  have h0 : d = u e₀ + p • equivFunOnFinite.symm fun i => d i / p := Finsupp.ext fun i => (Nat.mod_add_div _ _).symm
  rw [Finset.sum_eq_single e₀]
  · rw [if_pos (le_self_add.trans h0.ge), tsub_eq_of_eq_add_rev h0, coeff_expand_smul, hg, ← h0]
  · intro e _ he
    split_ifs with h
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 he
      refine coeff_expand_of_not_dvd p hp _ (i := i) fun h' => hi (Fin.ext ?_)
      exact (Nat.mod_eq_of_lt (e i).2).symm.trans ((Nat.modEq_iff_dvd' (h i)).2 h')
    · rfl
  · simp

end w581521.w380013.w442963
