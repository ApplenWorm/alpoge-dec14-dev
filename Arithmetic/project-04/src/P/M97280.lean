import P.M89406
import P.M16023
set_option autoImplicit false

namespace w901613.C
open E291425 MvPolynomial w018216
noncomputable section
section
variable {k Φ ι κ : Type} [Field k] [Field Φ] [Algebra k Φ] [Fintype ι] [Fintype κ] {v O : w877358 k Φ} {x : Φ}
  {y : ι → Φ} {p : ι → k}
omit [Fintype ι] in
theorem w703899 {h : Φ} (c : v.w615998 (h • y) p) : v.w615998 y p :=
  ⟨c.1, c.2.elim fun a e => ⟨a * h, fun i => by rw [mul_assoc]; exact e i⟩⟩
omit [Fintype κ] in
theorem w543918 (c : v.w615998 y p) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : v.w615998 (fun i => aeval y (G i)) fun i => eval p (G i) :=
  ⟨fun e => c.1 (nd p (congrFun e)), c.2.elim fun s e => ⟨s ^ a, fun i => by
    rw [← w399216 (hG i)]; exact w602365 zero_le_one e _⟩⟩
theorem w754557 [Infinite k] {A : MvPolynomial (Fin 2) k} {m : ℕ} (hA : A.IsHomogeneous m) (hx : Transcendental k x)
    (h : aeval ![x, 1] A = 0) : A = 0 := by
  have ev : ∀ {L : Type} [CommRing L] [Algebra k L] (c : L),
      Polynomial.aeval c (aeval ![Polynomial.X, 1] A : Polynomial k) = aeval ![c, 1] A := fun c => by
    rw [comp_aeval_apply]
    exact congrArg (aeval · A) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := _root_.transcendental_iff.1 hx _ ((ev x).trans h)
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right (X_ne_zero 1)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, map_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), w399216 hA] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))
theorem w220715 {c : k} (h : w820043 v x c) : v.w615998 ![x, 1] ![c, 1] :=
  ⟨fun e => one_ne_zero (congrFun e 1), 1, Fin.forall_fin_two.2 ⟨by simpa [w820043] using h, by simp⟩⟩
theorem w001120 (h : O.v121985 x < 0) : O.w615998 ![x, 1] ![1, 0] :=
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  ⟨fun e => one_ne_zero (congrFun e 0), x⁻¹, Fin.forall_fin_two.2
    ⟨by simp [x0], by simpa using (O.w271392 x⁻¹).mono (m := 1) (by rw [O.w926864]; omega)⟩⟩
omit [Fintype ι] in
theorem w651730 (c : v.w615998 y p) {a : k} (a0 : a ≠ 0) : v.w615998 y (a • p) :=
  ⟨smul_ne_zero a0 c.1, c.2.elim fun u e => ⟨a • u, fun j => by
    convert (e j).smul a using 1
    rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩⟩
theorem w014574.w723818 (h : w014574 O x) : O.w723818 ![x, 1] = O.v121985 x ∧ ∀ v, v ≠ O → v.w723818 ![x, 1] = 0 :=
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  ⟨w877358.w410975 (i := 0) (Fin.forall_fin_two.2 ⟨O.w271392 x, O.w520859.mono h.neg.le⟩) (by simp [O.v364476 x0]),
    fun v w573381 => w877358.w410975 (i := 1) (Fin.forall_fin_two.2 ⟨h.reg v w573381, v.w520859⟩) (by simp [w877358.w520643])⟩

variable [IsAlgClosed k] [CharZero k] [w030724 k Φ]
theorem w951490 (hy : y ≠ 0) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) (v : w877358 k Φ) :
    (fun i => aeval y (G i)) ≠ 0 ∧ v.w723818 (fun i => aeval y (G i)) = a * v.w723818 y := by
  obtain ⟨t, ht⟩ := v.w898610 hy
  obtain ⟨i, hi⟩ := not_forall.1 (mt (nd t) ht.1)
  rw [← ht.w454966 (hG i), w877358.w454966 (hG i)] at hi
  exact ⟨fun e => hi ((congrFun e i).symm ▸ v.w874764 _), w877358.w410975 (i := i)
    (fun j => by simpa using (w877358.w454966 (hG j)).1 (v.w921236 y _)) hi⟩
theorem w014574.v485645 (h : w014574 O x) {t : Fin 2 → k} (ht : t ≠ 0) : ∃ v : w877358 k Φ, v.w615998 ![x, 1] t := by
  by_cases e : t 1 = 0
  · refine ⟨O, ?_⟩
    convert w651730 (w001120 h.neg) (a := t 0) fun s => ht (_root_.funext (Fin.forall_fin_two.2 ⟨s, e⟩))
    exact _root_.funext (Fin.forall_fin_two.2 (by simp [e]))
  obtain ⟨a1, -, -⟩ := h.v121055 (t 0 / t 1)
  obtain ⟨T, t1, t2⟩ := w881394 (k := k) (x - algebraMap k Φ (t 0 / t 1))
  obtain ⟨v, w573381, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by have := a1.neg; rw [a1.reg.w445574]; omega))
  refine ⟨v, ?_⟩
  convert w651730 (w220715 (v.w520643.2 (.inr ((t1 v).1 w573381)))) e
  exact _root_.funext (Fin.forall_fin_two.2 (by simp [mul_div_cancel₀ _ e]))
theorem w014574.v185148 (h : w014574 O x) (h1 : O.v121985 x = -1) (N : ℕ) : ∀ b, w799124 O b → O.w961495 b (-N) →
    ∃ A : MvPolynomial (Fin 2) k, A.IsHomogeneous N ∧ aeval ![x, 1] A = b := by
  induction N with
  | zero =>
    intro b r e
    obtain ⟨c, rfl⟩ := r.const ((w016844 O le_rfl).1 e)
    exact ⟨C c, isHomogeneous_C _ c, aeval_C _ c⟩
  | succ N ih =>
    intro b r e
    obtain ⟨c, hc⟩ := v040221 (pow_ne_zero (N + 1) fun e : x = 0 => by simp [e] at h1) (e.mono (by simp [h1]))
    obtain ⟨A, a1, a2⟩ := ih _ (fun v w573381 => (r v w573381).v121055 ((h.reg.pow _ v w573381).smul c)) (hc.mono (by simp [h1]))
    exact ⟨_, (a1.mul (isHomogeneous_X k 1)).add ((isHomogeneous_X_pow 0 _).C_mul c), by simp [a2, Algebra.smul_def]⟩
end

variable {K : Type} [Field K] [NumberField K] {P P' : w300491 (w702044 K) 2}
theorem v467982 {ι τ : Type} (A : ι → MvPolynomial τ (w702044 K)) {j : ι} (h0 : A j ≠ 0)
    (h : ∀ σ : w702044 K ≃ₐ[K] w702044 K, ∃ c, ∀ i, map (σ : w702044 K →+* w702044 K) (A i) = C c * A i) :
    ∃ (s : w702044 K) (B : ι → MvPolynomial τ K), s ≠ 0 ∧ ∀ i, map (algebraMap K (w702044 K)) (B i) = C s * A i := by
  obtain ⟨α, a0⟩ := exists_coeff_ne_zero h0
  choose B hB using fun i => (mem_range_map_iff_coeffs_subset (f := algebraMap K (w702044 K))
    (x := C ((A j).coeff α)⁻¹ * A i)).2 fun t ht => (InfiniteGalois.mem_range_algebraMap_iff_fixed t).2 fun σ => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 ht
      obtain ⟨c, hc⟩ := h σ
      have e : ∀ i β, σ ((A i).coeff β) = c * (A i).coeff β := fun i β => by
        rw [← coeff_C_mul, ← hc, coeff_map]; rfl
      have c0 : c ≠ 0 := left_ne_zero_of_mul (e j α ▸ (map_ne_zero σ).2 a0)
      rw [coeff_C_mul, map_mul, map_inv₀, e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ c0]
  exact ⟨_, B, inv_ne_zero a0, hB⟩
omit [NumberField K] in
theorem w534253.map {σ : w702044 K ≃ₐ[K] w702044 K} {τ : P.Φ →+* P.Φ} (t : w534253 P σ τ) {ι : Type} {y : ι → P.Φ} (h : ∀ i, τ (y i) = y i)
    (A : MvPolynomial ι (w702044 K)) : τ (MvPolynomial.aeval y A) = MvPolynomial.aeval y (map (σ : w702044 K →+* w702044 K) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, t.1]; rfl
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h]
theorem v294300 (d : w673381 P) : ∃ (s : w702044 K) (q : v514832 K 2), s ≠ 0 ∧ map (algebraMap K (w702044 K)) q = C s * P.H := by
  obtain ⟨s, B, a, b⟩ := v467982 (fun _ : Unit => P.H) (j := ()) P.w425752.1 fun σ => by
    obtain ⟨τ, t⟩ := d σ
    have h1 := P.w425752.2.map (σ : w702044 K →+* w702044 K)
    obtain ⟨R, e⟩ := (P.w316870 h1).1 (by
      rw [← t.map t.2, (P.w316870 P.w425752.2).2 dvd_rfl, map_zero])
    rcases eq_or_ne R 0 with rfl | w575353
    · exact ⟨0, fun _ => by rw [e, mul_zero, C_0, zero_mul]⟩
    have h2 := h1.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain P.w425752.1 w575353, add_le_iff_nonpos_right, Nat.le_zero,
      totalDegree_eq_zero_iff_eq_C] at h2
    exact ⟨_, fun _ => by rw [e, mul_comm, ← h2]⟩
  exact ⟨s, _, a, b ()⟩

def w982008 {ι : Type} (m : ℕ) (A : ι → v514832 K 1) : Prop :=
  (∀ i, (A i).IsHomogeneous m) ∧ ∀ t, (∀ i, eval t (map (algebraMap K (w702044 K)) (A i)) = 0) → t = 0
def v751435 {ι : Type} (x : P.Φ) (A : ι → v514832 K 1) (i : ι) : P.Φ := aeval ![x, 1] (map (algebraMap K (w702044 K)) (A i))
variable {O : w877358 (w702044 K) P.Φ} {x : P.Φ}

theorem v901826 (d : w673381 P) (hO : v050344 P O) (h : v405338 P O x) (h1 : O.v121985 x = -1) :
    ∃ (A : Fin 3 → v514832 K 1) (u : P.Φ), w982008 P.e A ∧ v751435 x A = u • P.y := by
  classical
  have w370229 := O.w865027 h.1.neg.ne
  obtain ⟨_, ⟨u, ⟨u0, u1⟩, rfl⟩, w780697⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ u, (u ≠ 0 ∧ ∀ i, w799124 O (u * P.y i)) ∧ O.v121985 u = n)
    ⟨0, fun _ ⟨u, a, e⟩ => e ▸ by simpa [P.one] using (a.2 P.b).le⟩ (by
      choose p p0 p1 p2 _ using fun i => h.1.clear (P.y i)
      refine ⟨_, ∏ i, p i, ⟨Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i v w573381 => ?_⟩, rfl⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      simpa using (w877358.w961495.v227210 (s := Finset.univ.erase i) (n := fun _ => 0) fun j _ => p1 j v w573381).mul (p2 i v w573381))
  have w456038 : ∀ v, v ≠ O → v.w723818 (u • P.y) = 0 := fun v w573381 => by
    obtain ⟨i, hi⟩ : ∃ i, ¬ v.w961495 (u * P.y i) 1 := by_contra fun n => by
      obtain ⟨z, w617143, w020316, w209388, w574720⟩ := w736176 (fun s => s O x h.1.reg h1) w573381
      have z0 : z⁻¹ ≠ 0 := inv_ne_zero fun e => by simp [e] at w020316
      have := w780697 _ ⟨z⁻¹ * u, ⟨mul_ne_zero z0 u0, fun i w hw => by
        rw [mul_assoc, w877358.w219072 z0, w.w926864]
        by_cases e : w = v
        · rw [e, w209388]; exact by_contra fun s => n ⟨i, s⟩
        · rw [w574720 w e hw]; exact u1 i w hw⟩, rfl⟩
      rw [O.v232594 z0 u0, O.w926864] at this
      omega
    exact w877358.w410975 (i := i) (fun j => u1 j v w573381) hi
  have w475049 : O.w723818 (u • P.y) = -P.e := by
    rw [P.w314360, ← w884450 P.y u0, E291425.ht, finsum_eq_single _ O fun v w573381 => by rw [w456038 v w573381, neg_zero], neg_neg]
  choose A a1 a2 using fun i => h.1.v185148 h1 P.e _ (u1 i) (w475049 ▸ O.w403476 (u • P.y) i)
  obtain ⟨s, B, s0, b⟩ := v467982 A (j := P.b) (fun e => u0 (by simpa [e, P.one] using (a2 P.b).symm)) fun σ => by
    obtain ⟨τ, t⟩ := d σ
    obtain ⟨c, hc⟩ := w799124.const (O := O) (a := τ u / u) (fun v w573381 => by
      obtain ⟨i, i0, w674330⟩ := v.w792584 (smul_ne_zero u0 P.w312418)
      have r := (hO.v675756 t (u1 i) v w573381).mul (v.w271392 (u * P.y i)⁻¹)
      rwa [v.w926864, show v.v121985 (u * P.y i) = 0 from w674330.trans (w456038 v w573381), map_mul, t.2, ← div_eq_mul_inv,
        mul_div_mul_right _ _ (right_ne_zero_of_mul i0)] at r)
      (by rw [O.w620740 ((map_ne_zero τ).2 u0) u0, hO σ τ t, sub_self])
    refine ⟨c, fun i => sub_eq_zero.1 (w754557 (((a1 i).map _).sub ((a1 i).C_mul c)) w370229 ?_)⟩
    rw [map_sub, ← t.map (Fin.forall_fin_two.2 ⟨h.2 σ τ t, map_one τ⟩), map_mul, aeval_C, a2, ← hc, map_mul, t.2,
      ← mul_assoc, div_mul_cancel₀ _ u0, sub_self]
  refine ⟨B, algebraMap _ _ s * u, ⟨fun i => IsHomogeneous.of_map (algebraMap K (w702044 K)).injective
    (b i ▸ (a1 i).C_mul s), fun t ht => by_contra fun n => ?_⟩,
    _root_.funext fun i => by rw [v751435, b, map_mul, aeval_C, a2, ← mul_assoc]; rfl⟩
  obtain ⟨v, w573381⟩ := h.1.v485645 n
  obtain ⟨i, i0, w674330⟩ := v.w792584 (smul_ne_zero u0 P.w312418)
  have r := (w573381.w454966 (a1 i)).2 (by simpa [b, s0] using ht i)
  rw [w877358.w454966 (a1 i), a2] at r
  replace r := ((v.v364476 i0).1 r).trans_eq w674330
  by_cases e : v = O
  · rw [e, w475049, h.1.w723818.1, h1] at r; omega
  · rw [w456038 v e, h.1.w723818.2 v e] at r; omega

theorem w064358 (h : w014574 O x) {A B : Fin 3 → v514832 K 1} {a b : ℕ} (hA : w982008 a A) (hB : w982008 b B) {α β : P.Φ}
    {u : Fin 3 → P.Φ} (e : v751435 x A = α • u) (e' : v751435 x B = β • u) : a = b ∧ ∃ c : K, ∀ i, A i = C c * B i := by
  have n1 : (![x, 1] : Fin 2 → P.Φ) ≠ 0 := fun s => one_ne_zero (congrFun s 1)
  have w456038 : ∀ v : w877358 (w702044 K) P.Φ, v751435 x A ≠ 0 ∧ v.w723818 (v751435 x A) = _ := w951490 n1 (fun i => (hA.1 i).map _) hA.2
  have w475049 : ∀ v : w877358 (w702044 K) P.Φ, v751435 x B ≠ 0 ∧ v.w723818 (v751435 x B) = _ := w951490 n1 (fun i => (hB.1 i).map _) hB.2
  obtain ⟨a0, u0⟩ := smul_ne_zero_iff.1 (e ▸ (w456038 O).1)
  obtain ⟨w277002, -⟩ := smul_ne_zero_iff.1 (e' ▸ (w475049 O).1)
  have w303567 := fun v : w877358 (w702044 K) P.Φ => (v.w951896 u0 a0).symm.trans (e ▸ (w456038 v).2)
  have w824431 := fun v : w877358 (w702044 K) P.Φ => (v.w951896 u0 w277002).symm.trans (e' ▸ (w475049 v).2)
  obtain ⟨c, c0, rfl⟩ := w737929 O a0 w277002 fun v w573381 => by
    have := w303567 v
    have := w824431 v
    rw [h.w723818.2 v w573381] at *
    omega
  obtain rfl : a = b := by
    have s := w303567 O
    rw [O.v232594 ((map_ne_zero _).2 c0) w277002, O.w621130, zero_add, w824431, h.w723818.1] at s
    exact_mod_cast (mul_right_cancel₀ h.neg.ne s).symm
  have w353047 : ∀ i, map (algebraMap K (w702044 K)) (A i) = C c * map (algebraMap K (w702044 K)) (B i) := fun i =>
    sub_eq_zero.1 (w754557 (((hA.1 i).map _).sub (((hB.1 i).map _).C_mul c)) (O.w865027 h.neg.ne) (by
      rw [map_sub, map_mul, aeval_C, sub_eq_zero]
      exact (congrFun e i).trans ((mul_assoc _ _ _).trans (congrArg _ (congrFun e' i).symm))))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (w475049 O).1
  obtain ⟨γ, w586492⟩ := exists_coeff_ne_zero (show B j ≠ 0 from fun s => hj (by simp [v751435, s]))
  refine ⟨rfl, (A j).coeff γ / (B j).coeff γ, fun i => map_injective _ (algebraMap K (w702044 K)).injective ?_⟩
  rw [w353047, map_mul, map_C, map_div₀, ← coeff_map _ (A j), w353047, coeff_C_mul, coeff_map,
    mul_div_cancel_right₀ _ ((map_ne_zero _).2 w586492)]

omit [NumberField K] in
theorem v838904.v253188 {m : ℕ} (ψ : v838904 K 1 m) : w982008 m ψ.F := ⟨ψ.hom, fun t h => ψ.w458269 t fun i => by
  rw [aeval_def, ← eval_map]; exact h i⟩
omit [NumberField K] in
theorem w438933 {L ι τ : Type} [CommRing L] [Algebra (w702044 K) L] (y : τ → L) (F : ι → MvPolynomial τ K) (G : MvPolynomial ι K) :
    aeval y (map (algebraMap K (w702044 K)) (bind₁ F G)) =
      aeval (fun i => aeval y (map (algebraMap K (w702044 K)) (F i))) (map (algebraMap K (w702044 K)) G) := by
  rw [map_bind₁, aeval_bind₁]

theorem w175489 {δ m : ℕ} (f : w201436 K δ) (δ0 : 0 < δ) (o : Over (w199037 f δ0) P P') (h : w014574 O x) {z : P'.Φ}
    (ψ : v838904 K 1 m) (hψ : v751435 x ψ.F 0 = v751435 x ψ.F 1 * o.φ z) {A A' : Fin 3 → v514832 K 1} {u : P.Φ} {u' : P'.Φ}
    (n : w982008 P.e A) (e : v751435 x A = u • P.y) (n' : w982008 P'.e A') (e' : v751435 z A' = u' • P'.y) :
    m * P'.e = δ * P.e ∧ ∃ c : K, ∀ i, bind₁ ψ.F (A' i) = C c * bind₁ A (f.F i) := by
  rw [mul_comm δ]
  refine w064358 h ⟨fun i => (n'.1 i).aeval _ ψ.hom, fun t s => (v838904.v253188 ψ).2 t (congrFun (n'.2 _ fun i =>
      (w438933 t _ _).symm.trans (s i)))⟩ ⟨fun i => (f.hom i).aeval _ n.1, fun t s => n.2 t (congrFun
      ((w199037 f δ0).w721993 _ fun i => (w438933 t _ _).symm.trans (s i)))⟩ (α := v751435 x ψ.F 1 ^ P'.e * (o.φ u' * o.c))
    (β := u ^ δ) (u := (w199037 f δ0).v987712 P.y) (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · have k : v751435 x ψ.F = v751435 x ψ.F 1 • fun i => o.φ (![z, 1] i) :=
      _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)
    refine (w438933 _ _ _).trans ((congrArg (aeval · _) k).trans ?_)
    rw [w399216 ((n'.1 i).map _), ← w440942, show aeval _ _ = u' * P'.y i from congrFun e' i, map_mul, o.eq,
      Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]
  · exact (w438933 _ _ _).trans ((congrArg (aeval · _) e).trans (w399216 ((f.hom i).map _) _ _))

def w844389 (x : P.Φ) (S : Set (w877358 (w702044 K) P.Φ)) : Set (v954643 K 1) :=
  w752720 '' {a | ∃ v ∈ S, v.w615998 ![x, 1] (up (w752720 a))}
omit [NumberField K] in
theorem w272942 {ι : Type} {t t' : ι → K} {c : w702044 K} (h : up t' = c • up t) : ∃ a : K, t' = a • t := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, _root_.funext fun i => (algebraMap K (w702044 K)).injective (by simpa [up] using congrFun h i)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun j => (algebraMap K (w702044 K)).injective ?_⟩
  have a : algebraMap K (w702044 K) (t' i) = c * algebraMap K _ (t i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact congrFun h j
omit [NumberField K] in
theorem w175700 {S : Set (w877358 (w702044 K) P.Φ)} (h : S.Finite) : (w844389 x S).Finite ∧ 0 ∉ w844389 x S := by
  refine ⟨((h.biUnion fun v _ => Set.Subsingleton.finite (s := {a | v.w615998 ![x, 1] (up (w752720 a))})
    fun a s b s' => ?_).subset fun a z => ?_).image _, ?_⟩
  · obtain ⟨c, e⟩ := (s.v633342 s').elim fun _ => w272942
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    clear e s s'
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (e1.trans (mul_zero c)) one_ne_zero
    · obtain rfl : 0 = c := e1.trans (mul_one c)
      exact absurd (e0.trans (zero_mul a)) one_ne_zero
    · obtain rfl : 1 = c := e1.trans (mul_one c)
      exact congrArg some (e0.trans (one_mul a)).symm
  · exact z.elim fun v s => Set.mem_iUnion₂.2 ⟨v, s.1, s.2⟩
  · rintro ⟨a, ⟨v, -, s⟩, e⟩
    exact s.1 (by rw [e]; exact _root_.funext fun _ => map_zero _)
theorem v405338.w481399 (h : v405338 P O x) (d : w673381 P) {v : w877358 (w702044 K) P.Φ} (w573381 : v050344 P v) :
    ∃ a, v.w615998 ![x, 1] (up (w752720 a)) := by
  by_cases e : v = O
  · exact ⟨none, by
      convert e ▸ w001120 h.1.neg
      exact _root_.funext (Fin.forall_fin_two.2 ⟨map_one _, map_zero _⟩)⟩
  obtain ⟨c, hc⟩ := v.w280025 (h.1.reg v e)
  obtain ⟨a, rfl⟩ := h.val d w573381 hc
  exact ⟨some a, by
    convert w220715 hc
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)⟩
omit [NumberField K] in
theorem w982008.w481399 {ι : Type} {m : ℕ} {A : ι → v514832 K 1} (n : w982008 m A) {v : w877358 (w702044 K) P.Φ} {t : v954643 K 1}
    (h : v.w615998 ![x, 1] (up t)) : v.w615998 (v751435 x A) (up fun i => eval t (A i)) := by
  rw [show (up fun i => eval t (A i)) = fun i => eval (up t) (map (algebraMap K (w702044 K)) (A i)) from
    _root_.funext fun i => MvPolynomial.map_eval (algebraMap K (w702044 K)) t (A i)]
  exact w543918 h (fun i => (n.1 i).map _) n.2
theorem w219755 {m : ℕ} (φ : P'.Φ →ₐ[w702044 K] P.Φ) {O' : w877358 (w702044 K) P'.Φ} {z : P'.Φ} (h : v405338 P' O' z) (d : w673381 P')
    (ψ : v838904 K 1 m) (hψ : v751435 x ψ.F 0 = v751435 x ψ.F 1 * φ z) {S : Set (w877358 (w702044 K) P.Φ)} {S' : Set (w877358 (w702044 K) P'.Φ)}
    (hS : ∀ v ∈ S, v163401 φ v ∈ S' ∧ v050344 P' (v163401 φ v)) : ψ.v006515 (w844389 x S) (w844389 z S') := by
  rintro _ ⟨a, ⟨v, w573381, s⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.w481399 d (hS v w573381).2
  have w456038 := (v838904.v253188 ψ).w481399 s
  rw [show v751435 x ψ.F = v751435 x ψ.F 1 • fun i => φ (![z, 1] i) from
    _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)] at w456038
  obtain ⟨c, e⟩ := ((w703899 w456038).v633342 ⟨hb.1, hb.2.elim fun u e => ⟨φ u, fun i => by
    simpa only [map_sub, map_mul, AlgHom.commutes] using (w774954 φ v _).2 (e i)⟩⟩).elim fun _ => w272942
  exact ⟨c, fun n => hb.1 (by rw [e, n, zero_smul]; exact _root_.funext fun _ => map_zero _), b,
    ⟨_, (hS v w573381).1, hb⟩, e⟩

end
end w901613.C
