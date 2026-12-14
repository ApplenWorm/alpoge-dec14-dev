import P.M39456
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace w901613.w546555
open MvPolynomial E291425
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

abbrev w769829 : Filter ℕ := hyperfilter ℕ
def w460362 {X : Type} (a : Germ w769829 X) : ℕ → X := Quotient.out a
section
variable {X : Type}
theorem w370679 (a : Germ w769829 X) : ((w460362 a : ℕ → X) : Germ w769829 X) = a := Quotient.out_eq' a
theorem w146438 (f : ℕ → X) : ∀ᶠ n in w769829, w460362 (f : Germ w769829 X) n = f n := Germ.coe_eq.1 (w370679 _)
theorem w649216 {a b : Germ w769829 X} : a = b ↔ ∀ᶠ n in w769829, w460362 a n = w460362 b n :=
  ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h => (w370679 a).symm.trans ((Germ.coe_eq.2 h).trans (w370679 b))⟩
theorem w399698 (c : ℕ) : ∀ᶠ n in w769829, c ≤ n := (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le) (eventually_ge_atTop c)
theorem w709680 {p : ℕ → Prop} (h : ¬ ∀ᶠ n in w769829, p n) : ∀ᶠ n in w769829, ¬ p n := Ultrafilter.eventually_not.2 h
theorem w046667 {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in w769829, m n ≤ b) : ∃ e ≤ b, ∀ᶠ n in w769829, m n = e := by
  obtain ⟨e, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ) (P := fun e n => m n = e)
    (Set.finite_Iic b)).1 (h.mono fun n h => ⟨_, h, rfl⟩)
  exact ⟨e, h1, h2⟩
theorem w418405 {p : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in w769829, p n (x n)) : ∀ᶠ n in w769829, ∀ x, p n x := by
  by_contra e
  obtain ⟨x, hx⟩ := ((w709680 e).mono fun _ => not_forall.1).choice
  obtain ⟨n, a, b⟩ := (hx.and (h x)).exists
  exact a b
def v821038 {τ : Type} (n : ℕ) (y : τ → Germ w769829 X) : τ → X := fun i => w460362 (y i) n
theorem w020240 {τ : Type} [Finite τ] (x : ℕ → τ → X) : ∃ y : τ → Germ w769829 X, ∀ᶠ n in w769829, v821038 n y = x n :=
  ⟨fun i => (fun n => x n i : ℕ → X), (eventually_all.2 fun i => w146438 fun n => x n i).mono fun _ => _root_.funext⟩
theorem w601926 {τ : Type} [Finite τ] {p : ℕ → (τ → X) → Prop} (h : ∀ y : τ → Germ w769829 X, ∀ᶠ n in w769829, p n (v821038 n y)) :
    ∀ᶠ n in w769829, ∀ x, p n x := w418405 fun x => (w020240 x).elim fun y e => (e.and (h y)).mono fun _ a => a.1 ▸ a.2
end

variable {K τ τ' : Type} [Field K]
abbrev w656176 (K : Type) [Field K] : (ℕ → K) →+* Germ w769829 K := Germ.coeRingHom w769829
abbrev w383736 (K : Type) [Field K] : Algebra K (Germ w769829 K) := ((w656176 K).comp (Pi.constRingHom ℕ K)).toAlgebra
instance [CharZero K] : CharZero (Germ w769829 K) := ((w656176 K).comp (Pi.constRingHom ℕ K)).charZero_iff
  (RingHom.injective _) |>.1 inferInstance
instance [IsAlgClosed K] : IsAlgClosed (Germ w769829 K) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.mem_lifts_of_surjective (f := w656176 K) Quot.mk_surjective p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (Pi.evalRingHom (fun _ => K) i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨w656176 K x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from _root_.funext fun i =>
    (Polynomial.eval₂_at_apply (Pi.evalRingHom (fun _ => K) i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)),
    map_zero]
theorem w893990 {a : Germ w769829 K} {f : ℕ → K} (h : a = f) : ∀ᶠ n in w769829, w460362 a n = f n := h ▸ w146438 f
theorem w208315 : ∀ᶠ n in w769829, w460362 (0 : Germ w769829 K) n = 0 := w146438 fun _ => 0
theorem w157055 : ∀ᶠ n in w769829, w460362 (1 : Germ w769829 K) n = 1 := w146438 fun _ => 1
theorem w585212 (a b : Germ w769829 K) : ∀ᶠ n in w769829, w460362 (a + b) n = w460362 a n + w460362 b n :=
  w893990 (f := w460362 a + w460362 b) (by rw [Germ.coe_add, w370679, w370679])
theorem w256264 (a b : Germ w769829 K) : ∀ᶠ n in w769829, w460362 (a * b) n = w460362 a n * w460362 b n :=
  w893990 (f := w460362 a * w460362 b) (by rw [Germ.coe_mul, w370679, w370679])
theorem w005331 (a : Germ w769829 K) : ∀ᶠ n in w769829, w460362 (-a) n = -w460362 a n := w893990 (f := -w460362 a) (by rw [Germ.coe_neg, w370679])
theorem w796181 (a : Germ w769829 K) : ∀ᶠ n in w769829, w460362 a⁻¹ n = (w460362 a n)⁻¹ := w893990 (f := (w460362 a)⁻¹) (by rw [Germ.coe_inv, w370679])
theorem w619641 (a b : Germ w769829 K) : ∀ᶠ n in w769829, w460362 (a / b) n = w460362 a n / w460362 b n :=
  w893990 (f := w460362 a / w460362 b) (by rw [Germ.coe_div, w370679, w370679])
theorem w185373 {a : Germ w769829 K} : a = 0 ↔ ∀ᶠ n in w769829, w460362 a n = 0 :=
  ⟨fun h => h ▸ w208315, fun h => (w370679 a).symm.trans (Germ.coe_eq.2 h)⟩
theorem w387222 {a : Germ w769829 K} (h : a ≠ 0) : ∀ᶠ n in w769829, w460362 a n ≠ 0 := w709680 (mt w185373.2 h)
theorem w937067 {y : τ → Germ w769829 K} (h : y ≠ 0) : ∀ᶠ n in w769829, v821038 n y ≠ 0 :=
  (Function.ne_iff.1 h).elim fun i hi => (w387222 hi).mono fun _ a => Function.ne_iff.2 ⟨i, a⟩
def w716516 (E : ℕ → Subfield K) : Subfield (Germ w769829 K) where
  carrier := {a | ∀ᶠ n in w769829, w460362 a n ∈ E n}
  mul_mem' {a b} h h' := by filter_upwards [h, h', w256264 a b] with n x y z using z ▸ mul_mem x y
  one_mem' := w157055.mono fun _ h => by rw [h]; exact one_mem _
  add_mem' {a b} h h' := by filter_upwards [h, h', w585212 a b] with n x y z using z ▸ add_mem x y
  zero_mem' := w208315.mono fun _ h => by rw [h]; exact zero_mem _
  neg_mem' {a} h := by filter_upwards [h, w005331 a] with n x z using z ▸ neg_mem x
  inv_mem' a h := by filter_upwards [h, w796181 a] with n x z using z ▸ inv_mem x

def v387518 (n : ℕ) (A : MvPolynomial τ (Germ w769829 K)) : MvPolynomial τ K := ∑ α ∈ A.support, monomial α (w460362 (A.coeff α) n)
variable {A B : MvPolynomial τ (Germ w769829 K)}
open Classical in
theorem w270677 (n : ℕ) (α : τ →₀ ℕ) : (v387518 n A).coeff α = if α ∈ A.support then w460362 (A.coeff α) n else 0 := by
  simp only [v387518, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
theorem w683442 : ∀ᶠ n in w769829, ∀ (A : MvPolynomial τ (Germ w769829 K)) α, (v387518 n A).coeff α = w460362 (A.coeff α) n :=
  (w208315 (K := K)).mono fun n h A α => by
    rw [w270677]
    split_ifs with e
    exacts [rfl, by rw [notMem_support_iff.1 e, h]]
theorem w149641 {n : ℕ} {α : τ →₀ ℕ} (h : (v387518 n A).coeff α ≠ 0) : A.coeff α ≠ 0 := fun e =>
  h (by rw [w270677, if_neg (notMem_support_iff.2 e)])
theorem w323927 {M : Type} [AddCommMonoid M] {w : τ → M} {e : M} (h : A.IsWeightedHomogeneous w e) (n : ℕ) :
    (v387518 n A).IsWeightedHomogeneous w e := fun _ a => h (w149641 a)
theorem w985446 {e : ℕ} (h : A.IsHomogeneous e) (n : ℕ) : (v387518 n A).IsHomogeneous e := w323927 h n
theorem w727406 (A : MvPolynomial τ (Germ w769829 K)) : ∀ᶠ n in w769829, (v387518 n A).support = A.support := by
  filter_upwards [w683442 (τ := τ) (K := K), (eventually_all_finset A.support).2 fun α h => w387222 (mem_support_iff.1 h)]
    with n a b
  exact Finset.ext fun α => ⟨fun h => mem_support_iff.2 (w149641 (mem_support_iff.1 h)),
    fun h => mem_support_iff.2 ((a A α).trans_ne (b α h))⟩
theorem w696765 (A : MvPolynomial τ (Germ w769829 K)) : ∀ᶠ n in w769829, (v387518 n A).totalDegree = A.totalDegree :=
  (w727406 A).mono fun _ h => by rw [totalDegree, h, totalDegree]
theorem w788686 {e : ℕ} (h : ∀ᶠ n in w769829, (v387518 n A).IsHomogeneous e) : A.IsHomogeneous e :=
  (h.and (w727406 A)).exists.elim fun _ a _ b => a.1 (mem_support_iff.1 (a.2.ge (mem_support_iff.2 b)))
theorem w184217 : A = B ↔ ∀ᶠ n in w769829, v387518 n A = v387518 n B := ⟨fun h => h ▸ .of_forall fun _ => rfl, fun h =>
  MvPolynomial.ext _ _ fun α => w649216.2 ((h.and w683442).mono fun _ a => by rw [← a.2, ← a.2, a.1])⟩
theorem w409565 (n : ℕ) : v387518 n (0 : MvPolynomial τ (Germ w769829 K)) = 0 := by simp [v387518]
theorem w697597 (h : A ≠ 0) : ∀ᶠ n in w769829, v387518 n A ≠ 0 := w709680 fun e => h (w184217.2 (e.mono fun n a => a.trans (w409565 n).symm))
theorem w477376 (h : w042895 A) : ∀ᶠ n in w769829, w042895 (v387518 n A) :=
  (w697597 h.1).mono fun n a => (w042895.w647353 (w985446 h.2 n) a).1
theorem w953802 (P : MvPolynomial τ (ℕ → K)) : ∀ᶠ n in w769829, v387518 n (map (w656176 K) P) = map (Pi.evalRingHom (fun _ => K) n) P := by
  filter_upwards [w683442 (τ := τ) (K := K), (eventually_all_finset P.support).2 fun α _ => w146438 (P.coeff α),
    w208315 (K := K)] with n a b c
  ext α
  rw [a, coeff_map, coeff_map]
  by_cases e : α ∈ P.support
  exacts [b α e, by rw [notMem_support_iff.1 e, map_zero, c, map_zero]]
theorem w603538 (A : MvPolynomial τ (Germ w769829 K)) : ∃ P, map (w656176 K) P = A := map_surjective _ Quot.mk_surjective A
theorem w323827 (P : MvPolynomial τ K) : ∀ᶠ n in w769829, v387518 n (map ((w656176 K).comp (Pi.constRingHom ℕ K)) P) = P :=
  (w953802 (map (Pi.constRingHom ℕ K) P)).mono fun _ h => by rw [← map_map, h, map_map]; exact map_id P
theorem w330825 [Finite τ] (F : τ → MvPolynomial τ' (Germ w769829 K)) (A : MvPolynomial τ (Germ w769829 K)) :
    ∀ᶠ n in w769829, v387518 n (bind₁ F A) = bind₁ (fun i => v387518 n (F i)) (v387518 n A) := by
  obtain ⟨A, rfl⟩ := w603538 A
  choose G e using fun i => w603538 (F i)
  obtain rfl := _root_.funext e
  filter_upwards [w953802 A, w953802 (bind₁ G A), eventually_all.2 fun i => w953802 (G i)] with n a b c
  rw [← map_bind₁, a, b, map_bind₁, _root_.funext c]
theorem w364089 (A B : MvPolynomial τ (Germ w769829 K)) : ∀ᶠ n in w769829, v387518 n (A + B) = v387518 n A + v387518 n B := by
  obtain ⟨A, rfl⟩ := w603538 A
  obtain ⟨B, rfl⟩ := w603538 B
  filter_upwards [w953802 A, w953802 B, w953802 (A + B)] with n a b c
  rw [← map_add, a, b, c, map_add]
theorem w265935 (A B : MvPolynomial τ (Germ w769829 K)) : ∀ᶠ n in w769829, v387518 n (A * B) = v387518 n A * v387518 n B := by
  obtain ⟨A, rfl⟩ := w603538 A
  obtain ⟨B, rfl⟩ := w603538 B
  filter_upwards [w953802 A, w953802 B, w953802 (A * B)] with n a b c
  rw [← map_mul, a, b, c, map_mul]
theorem w656538 (c : Germ w769829 K) : ∀ᶠ n in w769829, v387518 n (C c : MvPolynomial τ _) = C (w460362 c n) :=
  (w953802 (C (w460362 c) : MvPolynomial τ _)).mono fun _ h => by
    rw [map_C, map_C, show w656176 K (w460362 c) = c from w370679 c] at h; exact h
theorem w830879 (i : τ) : ∀ᶠ n in w769829, v387518 n (X i : MvPolynomial τ (Germ w769829 K)) = X i :=
  (w953802 (X i : MvPolynomial τ (ℕ → K))).mono fun _ h => by rwa [map_X, map_X] at h
theorem w235259 (i : τ) (A : MvPolynomial τ (Germ w769829 K)) : ∀ᶠ n in w769829, v387518 n (pderiv i A) = pderiv i (v387518 n A) := by
  obtain ⟨A, rfl⟩ := w603538 A
  filter_upwards [w953802 A, w953802 (pderiv i A)] with n a b
  rw [pderiv_map, a, b, pderiv_map]
theorem w592225 (y : τ → Germ w769829 K) (A : MvPolynomial τ (Germ w769829 K)) :
    ∀ᶠ n in w769829, w460362 (eval y A) n = eval (v821038 n y) (v387518 n A) := by
  obtain ⟨A, rfl⟩ := w603538 A
  filter_upwards [w953802 A, w893990 (a := eval y (map (w656176 K) A)) (f := eval (fun i => w460362 (y i)) A) (by
    refine Eq.trans ?_ (eval₂_comp (w656176 K) (fun i => w460362 (y i)) A).symm
    rw [eval_map]
    exact congrArg (eval₂ _ · A) (_root_.funext fun i => (w370679 (y i)).symm))] with n a b
  rw [a, b, eval_map]
  exact eval₂_comp (Pi.evalRingHom (fun _ => K) n) _ A
theorem w712243 {y : τ → Germ w769829 K} : eval y A = 0 ↔ ∀ᶠ n in w769829, eval (v821038 n y) (v387518 n A) = 0 :=
  w185373.trans (eventually_congr ((w592225 y A).mono fun _ h => by rw [h]))

variable [Finite τ]
theorem w847230 (P : ℕ → MvPolynomial τ K) {b : ℕ} (h : ∀ᶠ n in w769829, (P n).totalDegree ≤ b) :
    ∃ A, ∀ᶠ n in w769829, v387518 n A = P n := by
  classical
  refine ⟨_, ((w953802 (∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset,
    monomial α fun n => (P n).coeff α)).and h).mono fun n a => a.1.trans (MvPolynomial.ext _ _ fun α => ?_)⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with e
  · rfl
  · exact (map_zero _).trans (notMem_support_iff.1 fun q => e ((Set.Finite.mem_toFinset _).2
      ((le_totalDegree q).trans a.2))).symm
theorem w847460 : A ∣ B ↔ ∀ᶠ n in w769829, v387518 n A ∣ v387518 n B := by
  refine ⟨fun ⟨c, h⟩ => (w265935 A c).mono fun n a => ⟨_, h ▸ a⟩, fun h => ?_⟩
  rcases eq_or_ne B 0 with rfl | b
  · exact dvd_zero A
  obtain ⟨c, hc⟩ := h.choice
  obtain ⟨c', e⟩ := w847230 c (b := B.totalDegree) (by
    filter_upwards [hc, w697597 b, w696765 B] with n x y z
    exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
  exact ⟨c', w184217.2 (by filter_upwards [hc, e, w265935 A c'] with n x y z using by rw [z, y, x])⟩
theorem w882893 : IsUnit A ↔ ∀ᶠ n in w769829, IsUnit (v387518 n A) := by
  rw [isUnit_iff_dvd_one, w847460]
  exact eventually_congr ((w323827 (1 : MvPolynomial τ K)).mono fun _ h => by
    rw [map_one] at h; rw [h, isUnit_iff_dvd_one])
theorem w724887 : Prime A ↔ ∀ᶠ n in w769829, Prime (v387518 n A) := by
  simp only [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun h => ?_, fun h => ⟨fun u => ((w882893.1 u).and h).exists.elim fun _ a => a.2.not_isUnit a.1,
    fun b c e => ?_⟩⟩
  · filter_upwards [w709680 (mt w882893.2 h.not_isUnit), w418405 (p := fun n (x : _ × _) => v387518 n A = x.1 * x.2 →
      IsUnit x.1 ∨ IsUnit x.2) fun x => by
        by_cases e : ∀ᶠ n in w769829, v387518 n A = (x n).1 * (x n).2
        · obtain ⟨b, hb⟩ := w847230 (fun n => (x n).1) (b := A.totalDegree) (by
            filter_upwards [e, w697597 h.ne_zero, w696765 A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro _ x.symm) y)
          obtain ⟨c, hc⟩ := w847230 (fun n => (x n).2) (b := A.totalDegree) (by
            filter_upwards [e, w697597 h.ne_zero, w696765 A] with n x y z
            exact z ▸ totalDegree_le_of_dvd_of_isDomain (Dvd.intro_left _ x.symm) y)
          rcases h.isUnit_or_isUnit (w184217.2 (by
            filter_upwards [e, hb, hc, w265935 b c] with n x y z w using by rw [w, y, z, x])) with u | u
          exacts [((w882893.1 u).and hb).mono fun _ a _ => .inl (a.2 ▸ a.1),
            ((w882893.1 u).and hc).mono fun _ a _ => .inr (a.2 ▸ a.1)]
        · exact (w709680 e).mono fun _ a b => (a b).elim] with n a b
    exact ⟨a, fun x y => b (x, y)⟩
  · exact (Ultrafilter.eventually_or.1 ((h.and (w265935 b c)).mono fun _ a => a.1.isUnit_or_isUnit (e ▸ a.2))).imp
      w882893.2 w882893.2

theorem transfer [IsAlgClosed K] {Z : Set (MvPolynomial τ K)} {H : MvPolynomial τ K}
    (h : ∀ y, (∀ G ∈ Z, eval y G = 0) → eval y H = 0) {L : Type} [Field L] [Algebra K L] (y : τ → L)
    (hy : ∀ G ∈ Z, aeval y G = 0) : aeval y H = 0 := by
  obtain ⟨n, hn⟩ : H ∈ (Ideal.span Z).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    exact fun x hx => h x fun G e => hx G (Ideal.subset_span e)
  exact eq_zero_of_pow_eq_zero ((map_pow _ _ _).symm.trans
    ((Ideal.span_le (I := RingHom.ker (aeval y : MvPolynomial τ K →ₐ[K] L))).2 hy hn))

end
end w901613.w546555
