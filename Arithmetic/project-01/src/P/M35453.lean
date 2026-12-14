import P.M52151

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w227218

open MvPolynomial

section w738162

variable {σ ν : Type}

theorem w310208 {H : MvPolynomial σ ℂ} {D : ℕ} (hH : H.IsHomogeneous D)
    (t : ℂ) (y : σ → ℂ) : eval (t • y) H = t ^ D * eval y H := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have e : ∑ i ∈ d.support, d i = D := by
    have := hH (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, e]
  ring

def v449027 : Option ν → Option (Option ν) := fun o => o.elim none fun k => some (some k)

theorem w358654 : Function.Injective (v449027 (ν := ν)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [v449027]

noncomputable def w295700 :
    MvPolynomial (Option (Option ν)) ℂ →ₐ[ℂ] MvPolynomial (Option ν) ℂ :=
  aeval fun o => o.elim (X none) fun o' => o'.elim 1 fun k => X (some k)

noncomputable def v089293 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    MvPolynomial (Option (Option ν)) ℂ :=
  ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename v449027 B) * X (some none) ^ (D - j)

theorem v786488 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (v089293 D B).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have := (homogeneousComponent_isHomogeneous j (rename v449027 B)).mul
    ((isHomogeneous_X ℂ (some none : Option (Option ν))).pow (D - j))
  convert this using 1
  rw [Finset.mem_range] at hj
  omega

theorem w835830 (B : MvPolynomial (Option ν) ℂ) :
    w295700 (rename v449027 B) = B := by
  rw [w295700, aeval_rename]
  convert aeval_X_left_apply B
  funext o
  rcases o with _ | _ <;> rfl

theorem w232234 {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) :
    w295700 (v089293 D B) = B := by
  have e : ∑ j ∈ Finset.range (D + 1), homogeneousComponent j (rename v449027 B) =
      rename v449027 B := by
    conv_rhs => rw [← sum_homogeneousComponent (rename v449027 B)]
    refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun j _ hj => ?_).symm
    · have := totalDegree_rename_le v449027 B
      omega
    · refine homogeneousComponent_eq_zero _ _ ?_
      rw [Finset.mem_range] at hj
      omega
  have one : w295700 (X (some none) : MvPolynomial (Option (Option ν)) ℂ) = 1 := by
    simp [w295700]
  simp only [v089293, map_sum, map_mul, map_pow, one, one_pow, mul_one]
  rw [← map_sum, e, w835830]

theorem w124193 (D : ℕ) (B : MvPolynomial (Option ν) ℂ) :
    (v089293 D B).degreeOf none ≤ B.degreeOf none := by
  classical
  refine (degreeOf_sum_le _ _ _).trans
    (Finset.sup_le fun j _ => (degreeOf_mul_le _ _ _).trans ?_)
  have h1 : (homogeneousComponent j (rename v449027 B)).degreeOf none ≤ B.degreeOf none := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [← degreeOf_rename_of_injective w358654 none]
    refine monomial_le_degreeOf _ ?_
    rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
    rw [MvPolynomial.mem_support_iff]
    split_ifs at hm
    · exact hm
    · exact absurd rfl hm
  have h2 : (X (some none) ^ (D - j) : MvPolynomial (Option (Option ν)) ℂ).degreeOf none = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans ?_)
    simp [degreeOf_X]
  omega

theorem w749066 (y : Option (Option ν) → ℂ) (hy : y (some none) = 1)
    (H : MvPolynomial (Option (Option ν)) ℂ) : eval (y ∘ v449027) (w295700 H) = eval y H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [w295700]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, map_mul, hp]
    congr 1
    rcases o with _ | _ | k <;> simp [w295700, v449027, hy]

theorem w319261 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (y : Option (Option ν) → ℂ) (hy : y (some none) ≠ 0) :
    eval y H =
      y (some none) ^ D * eval (fun o => y (v449027 o) / y (some none)) (w295700 H) := by
  have e : y = y (some none) • fun o => y o / y (some none) := funext fun o => by
    simp [mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [w310208 hH]
  congr 1
  exact (w749066 _ (div_self hy) H).symm

theorem w009702 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) (h : w295700 H = 0) : H = 0 := by
  have : H * X (some none) = 0 := MvPolynomial.funext fun y => by
    rw [map_mul, eval_X, map_zero]
    by_cases hy : y (some none) = 0
    · rw [hy, mul_zero]
    · rw [w319261 hH y hy, h, map_zero, mul_zero, zero_mul]
  exact (mul_eq_zero.1 this).resolve_right (X_ne_zero _)

end w738162

section w552837

variable {ν A : Type} (q : A → Option (Option ν) → ℂ)

noncomputable def w226800 (a : A) (o : Option ν) : ℂ := q a (v449027 o) / q a (some none)

def w138053 (B : MvPolynomial (Option ν) ℂ) : Prop :=
  ∀ a, q a (some none) ≠ 0 → eval (w226800 q a) B = 0

def w356710 (D k : ℕ) : Prop := ∃ Q : MvPolynomial (Option (Option ν)) ℂ,
  Q ≠ 0 ∧ Q.IsHomogeneous D ∧ Q.degreeOf none ≤ k ∧ ∀ a, eval (q a) Q = 0

variable {q}

theorem v851750 {D : ℕ} {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) {a : A}
    (ha : q a (some none) ≠ 0) :
    eval (q a) (v089293 D B) = q a (some none) ^ D * eval (w226800 q a) B := by
  rw [w319261 (v786488 D B) _ ha, w232234 hB]
  rfl

theorem w246595 {H : MvPolynomial (Option (Option ν)) ℂ} {D : ℕ}
    (hH : H.IsHomogeneous D) {a : A} (ha : q a (some none) ≠ 0) :
    eval (q a) H = q a (some none) ^ D * eval (w226800 q a) (w295700 H) :=
  w319261 hH _ ha

theorem w675792 (common : v834990.w400591 q) {B₁ B₂ : MvPolynomial (Option ν) ℂ}
    (h : w138053 q (B₁ * B₂)) : w138053 q B₁ ∨ w138053 q B₂ := by
  by_contra hn
  rw [not_or] at hn
  obtain ⟨n₁, n₂⟩ := hn
  simp only [w138053, not_forall, exists_prop] at n₁ n₂
  obtain ⟨a₁, h₁, e₁⟩ := n₁
  obtain ⟨a₂, h₂, e₂⟩ := n₂
  let H : Option Bool → MvPolynomial (Option (Option ν)) ℂ := fun t => t.elim (X (some none))
    fun b => cond b (v089293 B₁.totalDegree B₁) (v089293 B₂.totalDegree B₂)
  obtain ⟨a, ha⟩ := common (Option Bool) H <| by
    rintro (_ | _ | _)
    · exact ⟨⟨1, isHomogeneous_X _ _⟩, a₁, by simpa [H] using h₁⟩
    · refine ⟨⟨_, v786488 _ _⟩, a₂, ?_⟩
      simp only [H, Option.elim, Bool.cond_false]
      rw [v851750 le_rfl h₂]
      exact mul_ne_zero (pow_ne_zero _ h₂) e₂
    · refine ⟨⟨_, v786488 _ _⟩, a₁, ?_⟩
      simp only [H, Option.elim, Bool.cond_true]
      rw [v851750 le_rfl h₁]
      exact mul_ne_zero (pow_ne_zero _ h₁) e₁
  have h0 : q a (some none) ≠ 0 := by simpa [H] using ha none
  have n1 := ha (some true)
  have w570428 := ha (some false)
  simp only [H, Option.elim, Bool.cond_true, Bool.cond_false] at n1 w570428
  rw [v851750 le_rfl h0] at n1 w570428
  have := h a h0
  rw [map_mul] at this
  exact mul_ne_zero (right_ne_zero_of_mul n1) (right_ne_zero_of_mul w570428) this

variable (free : ∀ (Q : MvPolynomial (Option ν) ℂ) n, Q.IsHomogeneous n →
  (∀ a, eval (q a ∘ some) Q = 0) → Q = 0)
include free

theorem v257294 : ∃ a, q a (some none) ≠ 0 := by
  by_contra! h
  exact X_ne_zero (R := ℂ) (none : Option ν)
    (free _ 1 (isHomogeneous_X _ _) fun a => by simpa using h a)

theorem w662878 (common : v834990.w400591 q) {D : ℕ}
    {B : MvPolynomial (Option ν) ℂ} (hB : B.totalDegree ≤ D) (w573381 : w138053 q B) (a : A) :
    eval (q a) (v089293 D B) = 0 := by
  by_contra h
  obtain ⟨a', ha'⟩ := common Bool (fun t => cond t (v089293 D B) (X (some none))) <| by
    rintro (_ | _)
    · obtain ⟨a₀, h₀⟩ := v257294 free
      exact ⟨⟨1, isHomogeneous_X _ _⟩, a₀, by simpa using h₀⟩
    · exact ⟨⟨D, v786488 D B⟩, a, h⟩
  have h0 : q a' (some none) ≠ 0 := by simpa using ha' false
  have := ha' true
  simp only [Bool.cond_true] at this
  rw [v851750 hB h0, w573381 a' h0, mul_zero] at this
  exact this rfl

theorem w835785 (D : ℕ) : ¬w356710 q D 0 := by
  rintro ⟨Q, w828684, hQ, d0, w573381⟩
  obtain ⟨R, rfl⟩ := exists_rename_eq_of_vars_subset_range Q some (Option.some_injective _)
    fun o ho => by
      rcases o with _ | o
      · exact absurd (Nat.le_zero.1 d0) (mem_vars_iff_degreeOf_ne_zero.1 (Finset.mem_coe.1 ho))
      · exact ⟨o, rfl⟩
  refine w828684 ?_
  rw [free R D ((IsHomogeneous.rename_isHomogeneous_iff (Option.some_injective _)).1 hQ)
    fun a => by simpa only [eval_rename] using w573381 a, map_zero]

theorem w886530 (common : v834990.w400591 q) {D k : ℕ}
    (hk : ∀ j < k, ¬w356710 q D j) {B : MvPolynomial (Option ν) ℂ} (w858269 : B ≠ 0)
    (hB : B.totalDegree ≤ D) (w573381 : w138053 q B) : k ≤ B.degreeOf none := by
  by_contra! h
  exact hk _ h ⟨v089293 D B, fun e => w858269 (by rw [← w232234 hB, e, map_zero]),
    v786488 D B, w124193 D B,
    w662878 free common hB w573381⟩

end w552837

theorem w354140 {κ : Type} [Fintype κ] (d : ℕ) : ∀ Q : MvPolynomial κ ℂ, Q.IsHomogeneous d →
    ∃ ρ : (Fin d → κ) → ℂ, Q = ∑ m, C (ρ m) * ∏ j, X (m j) ∧
      ∀ m, ρ m ≠ 0 → (∑ j, Finsupp.single (m j) 1) ∈ Q.support := by
  classical
  induction d with
  | zero =>
    intro Q hQ
    obtain ⟨c, rfl⟩ : ∃ c, Q = C c :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ)⟩
    refine ⟨fun _ => c, by simp, fun m hm => ?_⟩
    simpa [MvPolynomial.mem_support_iff] using hm
  | succ d ih =>
    intro Q hQ
    choose ρ hρ hs using fun i => ih (pderiv i Q) hQ.pderiv
    refine ⟨fun m => ((d + 1 : ℕ) : ℂ)⁻¹ * ρ (m 0) (Fin.tail m), ?_, fun m hm => ?_⟩
    · have e : Q = C ((d + 1 : ℕ) : ℂ)⁻¹ * ∑ i, X i * pderiv i Q := by
        rw [hQ.sum_X_mul_pderiv, nsmul_eq_mul, ← mul_assoc,
          ← map_natCast (C : ℂ →+* MvPolynomial κ ℂ), ← C_mul,
          inv_mul_cancel₀ (Nat.cast_ne_zero.2 d.succ_ne_zero), C_1, one_mul]
      rw [e, ← (Fin.consEquiv fun _ => κ).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hρ i, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, C_mul]
      change _ = C _ * C (ρ i m) * _
      ring
    · have h := hs (m 0) (Fin.tail m) (right_ne_zero_of_mul hm)
      rw [MvPolynomial.mem_support_iff, coeff_pderiv] at h
      rw [MvPolynomial.mem_support_iff]
      convert left_ne_zero_of_mul h using 2
      rw [Fin.sum_univ_succ, add_comm]
      rfl

open Polynomial in
theorem w109457 {R K : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R] [Field K]
    [CharZero K] [Algebra R K] [IsFractionRing R K] (V : R[X] → Prop) (t : R[X] → ℕ) {D k : ℕ}
    (w450000 : 0 < k) (hV : ∀ A B, V (A * B) → V A ∨ V B)
    (ht : ∀ A B, A ≠ 0 → B ≠ 0 → t (A * B) = t A + t B)
    (least : ∀ A, A ≠ 0 → t A ≤ D → V A → k ≤ A.natDegree) {P : R[X]} (P0 : P ≠ 0)
    (w801325 : t P ≤ D) (w176595 : V P) (hk : P.natDegree ≤ k) :
    0 < P.natDegree ∧ (P.map (algebraMap R K)).Separable := by
  let _ := Classical.arbitrary (NormalizedGCDMonoid R)
  have e := P.eq_C_content_mul_primPart
  have c0 : P.content ≠ 0 := Polynomial.content_eq_zero_iff.not.2 P0
  have C0 : Polynomial.C P.content ≠ 0 := Polynomial.C_ne_zero.2 c0
  have p0 := P.primPart_ne_zero
  have w525304 := ht _ _ C0 p0
  rw [← e] at w525304
  have prim := P.isPrimitive_primPart
  have hd := P.natDegree_primPart
  have w117922 := least P P0 w801325 w176595
  have w901644 : V P.primPart := (hV _ _ (e ▸ w176595)).resolve_left fun h => by
    have := least _ C0 (by omega) h
    rw [Polynomial.natDegree_C] at this
    omega
  have w403806 : Irreducible P.primPart := by
    refine ⟨fun hu => ?_, fun A B hAB => ?_⟩
    · have := natDegree_eq_zero_of_isUnit hu
      omega
    · have w160042 : A ≠ 0 := by rintro rfl; rw [zero_mul] at hAB; exact p0 hAB
      have w858269 : B ≠ 0 := by rintro rfl; rw [mul_zero] at hAB; exact p0 hAB
      have w534630 := ht _ _ w160042 w858269
      have w363657 := natDegree_mul w160042 w858269
      rw [← hAB] at w534630 w363657
      have unit : ∀ E F : R[X], P.primPart = E * F → F.natDegree = 0 → IsUnit F :=
        fun E F h hF => by
          have w772004 := Polynomial.eq_C_of_natDegree_eq_zero hF
          rw [w772004]
          refine Polynomial.isUnit_C.2 (prim _ ?_)
          rw [h]
          exact dvd_mul_of_dvd_right ⟨1, by rw [mul_one]; exact w772004⟩ E
      rcases hV _ _ (hAB ▸ w901644) with h | h
      · have := least A w160042 (by omega) h
        exact Or.inr (unit A B hAB (by omega))
      · have := least B w858269 (by omega) h
        exact Or.inl (unit B A (hAB.trans (mul_comm A B)) (by omega))
  refine ⟨w450000.trans_le w117922, ?_⟩
  have sep := ((prim.irreducible_iff_irreducible_map_fraction_map (K := K)).1 w403806).separable
  rw [e, Polynomial.map_mul, Polynomial.map_C]
  refine sep.of_dvd ((Polynomial.isUnit_C.2 ?_).mul_left_dvd.2 dvd_rfl)
  exact ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 c0).isUnit

theorem w468602 {ν R S : Type} [CommRing R] [CommRing S] [Algebra R S] (x : ν → S)
    (t : S) (B : MvPolynomial (Option ν) R) :
    (optionEquivLeft R ν B).eval₂ (aeval x).toRingHom t = aeval (fun o => o.elim t x) B := by
  induction B using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p r hp hr => simp only [map_add, Polynomial.eval₂_add, hp, hr]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

end w227218

open w227218 MvPolynomial in
theorem w824428 : w920012 := by
  intro _ G M L _ z hz M₀ hM f i hf δ
  classical
  let e : Option (Option (Fin G)) → w529675 (Fin G) 4 := fun o => o.elim i f
  let q : V (Fin G) → Option (Option (Fin G)) → ℂ := fun a => v779970 4 z.Ω a ∘ e
  have even : Even 4 := by decide
  have common : v834990.w400591 q := v834990.w031822 z.w499241 even e
  have free : ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n →
      (∀ a, eval (q a ∘ some) Q = 0) → Q = 0 := hf
  have w261796 : ∃ k, w356710 q δ k := by
    obtain ⟨Q, w828684, hQ, w573381⟩ := v834990.w261796 z.w499241 even four_ne_zero e
    exact ⟨δ, Q, w828684, hQ, (degreeOf_le_totalDegree _ _).trans hQ.totalDegree_le, w573381⟩
  set k := Nat.find w261796
  obtain ⟨Q₀, w602463, w686030, w482317, w204211⟩ := Nat.find_spec w261796
  have w450000 : 0 < k := Nat.pos_of_ne_zero fun h =>
    w835785 free δ (h ▸ Nat.find_spec w261796)
  have least : ∀ B : MvPolynomial (Option (Fin G)) ℂ, B ≠ 0 → B.totalDegree ≤ δ →
      w138053 q B → k ≤ B.degreeOf none := fun B w858269 hB w573381 =>
    w886530 free common (fun j hj => Nat.find_min w261796 hj) w858269 hB w573381
  obtain ⟨ρ, w973590, w439196⟩ := w354140 δ Q₀ w686030
  obtain ⟨y₀, hy₀⟩ : ∃ y, eval y Q₀ ≠ 0 := by
    by_contra! h
    exact w602463 (MvPolynomial.funext fun y => by simp [h y])
  choose x hx hh using w692273 G 4 M L z M₀ (dvd_trans (dvd_mul_right 4 _) hM)
  let w361913 : (Fin δ → Option (Option (Fin G))) → ℕ := fun m => ∑ j, Finsupp.single (m j) 1 none
  let r : ((Fin G → ℤ) × (Fin G → ℤ)) ⊕ {m // k < w361913 m} → (Fin δ → Option (Option (Fin G))) → L :=
    Sum.elim (fun l m => ∏ j, x l (e (m j))) fun m' m => if m = m'.1 then 1 else 0
  have scale : ∀ l, ∃ c : ℂ, c ≠ 0 ∧ ∀ m : Fin δ → Option (Option (Fin G)),
      ∏ j, q (v422919 M l) (m j) = c ^ δ * z.i (∏ j, x l (e (m j))) := fun l => by
    obtain ⟨c, c0, hc⟩ := hx l
    refine ⟨c, c0, fun m => ?_⟩
    simp only [q, Function.comp_apply, hc, Pi.smul_apply, smul_eq_mul, map_prod,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨v, v1, v2, -, w490815⟩ := v834990.w696618 z.i r (h := δ * logHeight z.y)
    (mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (by
      rintro (l | ⟨m', hm'⟩)
      · refine (v834990.w465102 fun _ : Fin δ => x l ∘ e).trans ?_
        refine (Finset.sum_le_sum fun _ _ => (logHeight_comp_le e (x l)).trans (hh l)).trans ?_
        simp
      · have w694113 : (r (Sum.inr ⟨m', hm'⟩)) ^ 3 = r (Sum.inr ⟨m', hm'⟩) := funext fun m => by
          simp only [r, Sum.elim_inr, Pi.pow_apply]
          split_ifs <;> norm_num
        have := logHeight_pow (r (Sum.inr ⟨m', hm'⟩)) 3
        rw [w694113, Nat.cast_ofNat] at this
        have : logHeight (r (Sum.inr ⟨m', hm'⟩)) = 0 := by linarith
        rw [this]
        exact mul_nonneg δ.cast_nonneg (logHeight_nonneg _))
    (fun m => ∏ j, y₀ (m j)) ρ
    (by
      rintro (l | ⟨m', hm'⟩)
      · obtain ⟨c, c0, hc⟩ := scale l
        have h := w204211 (v422919 M l)
        rw [w973590] at h
        simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at h
        simp_rw [hc] at h
        refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero δ c0)
        rw [Finset.mul_sum, ← h]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [r, Sum.elim_inl]
        ring
      · simp only [r, Sum.elim_inr, apply_ite z.i, map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        by_contra hρ
        have := (monomial_le_degreeOf none (w439196 m' hρ)).trans w482317
        simp only [Finsupp.coe_finsetSum, Finset.sum_apply] at this
        exact absurd this (not_le.2 hm'))
    (by
      rw [w973590] at hy₀
      simpa using hy₀)
  have w564902 : ∀ m, k < w361913 m → v m = 0 := fun m hm => by
    simpa [r] using v1 (Sum.inr ⟨m, hm⟩)
  have hzi : ∀ c : L, z.i c = algebraMap w340002 ℂ (c : w340002) := fun c => by rw [hz]; rfl
  let w398590 : MvPolynomial (Option (Option (Fin G))) ℂ := ∑ m, C (z.i (v m)) * ∏ j, X (m j)
  have w715335 : w398590.IsHomogeneous δ := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul
    (by simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ (m j)) _
  have w558656 : w398590 ≠ 0 := fun h => v2 (by simpa [w398590] using congrArg (eval y₀) h)
  have w522281 : ∀ a, eval (q a) w398590 = 0 := fun a => by
    have := v834990.w596874 w111656 z.w499241 even M₀ hM e
      (fun m => z.i (v m)) (fun l => by
        obtain ⟨c, c0, hc⟩ := scale l
        have h := congrArg z.i (v1 (Sum.inl l))
        simp only [r, Sum.elim_inl, map_sum, map_mul, map_zero] at h
        have hc' : ∀ m : Fin δ → Option (Option (Fin G)),
            ∏ j, v779970 4 z.Ω (v422919 M l) (e (m j)) = c ^ δ * z.i (∏ j, x l (e (m j))) := hc
        change ∑ m, z.i (v m) * ∏ j, v779970 4 z.Ω (v422919 M l) (e (m j)) = 0
        simp_rw [hc', mul_left_comm _ (c ^ δ), ← Finset.mul_sum, h, mul_zero]) a
    simpa [w398590, q] using this
  let w294945 : MvPolynomial (Option (Fin G)) w340002 :=
    ∑ m, C (v m : w340002) * ∏ j, (m j).elim (X none) fun o => o.elim 1 fun k => X (some k)
  have w608122 : optionEquivLeft w340002 (Fin G) w294945 = v748800 v := by
    simp only [w294945, v748800, map_sum, map_mul, map_prod, optionEquivLeft_C]
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  have w363834 : map (algebraMap w340002 ℂ) w294945 = w295700 w398590 := by
    simp only [w294945, w398590, map_sum, map_mul, map_C, map_prod, hzi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [w295700, aeval_C]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    rcases m j with _ | _ | k <;> simp
  have w153517 : w138053 q (map (algebraMap w340002 ℂ) w294945) := fun a ha => by
    have := w522281 a
    rw [w246595 w715335 ha, ← w363834] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ha)
  have w046839 : w294945 ≠ 0 := fun h =>
    w558656 (w009702 w715335 (by rw [← w363834, h, map_zero]))
  have w356115 : w294945.totalDegree ≤ δ := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j _ => (?_ : _ ≤ 1)).trans (by simp))
    rcases m j with _ | _ | k <;> simp [totalDegree_X]
  have w237790 : (v748800 v).natDegree ≤ k := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
    by_cases hm : v m = 0
    · simp [hm]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    refine le_trans (Finset.sum_le_sum fun j _ => (?_ : _ ≤ Finsupp.single (m j) 1 none)) ?_
    · rcases m j with _ | _ | k <;> simp
    · exact not_lt.1 (mt (w564902 m) hm)
  have inj := (algebraMap w340002 ℂ).injective
  let back := (optionEquivLeft w340002 (Fin G)).symm
  have w070252 : ∀ A : (MvPolynomial (Fin G) w340002)[X], A ≠ 0 → (back A).totalDegree ≤ δ →
      w138053 q (map (algebraMap w340002 ℂ) (back A)) → k ≤ A.natDegree := by
    intro A w160042 w563421 w573381
    have w858269 : map (algebraMap w340002 ℂ) (back A) ≠ 0 := by
      rw [Ne, ← map_zero (map (algebraMap w340002 ℂ)), (map_injective _ inj).eq_iff]
      simpa [back] using w160042
    have t : (map (algebraMap w340002 ℂ) (back A)).totalDegree ≤ δ :=
      le_trans (Finset.sup_mono (support_map_subset _ _)) w563421
    have d : (map (algebraMap w340002 ℂ) (back A)).degreeOf none ≤ (back A).degreeOf none :=
      degreeOf_le_iff.2 fun m hm => monomial_le_degreeOf _ (support_map_subset _ _ hm)
    have := (least _ w858269 t w573381).trans d
    rwa [← natDegree_optionEquivLeft, AlgEquiv.apply_symm_apply] at this
  have sep := w109457 (K := FractionRing (MvPolynomial (Fin G) w340002))
    (fun A => w138053 q (map (algebraMap w340002 ℂ) (back A))) (fun A => (back A).totalDegree) w450000
    (fun A B h => w675792 common (by simpa only [map_mul] using h))
    (fun A B w160042 w858269 => by
      simp only [map_mul]
      exact totalDegree_mul_of_isDomain (by simpa [back] using w160042) (by simpa [back] using w858269))
    w070252 (P := v748800 v) (by rw [← w608122]; simpa using w046839)
    (by rw [← w608122, AlgEquiv.symm_apply_apply]; exact w356115)
    (by rw [← w608122, AlgEquiv.symm_apply_apply]; exact w153517) w237790
  refine ⟨v, sep, ?_, fun b hb => ?_⟩
  · refine w490815.trans (le_of_eq ?_)
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  · rw [← w608122, w468602, aeval_def, eval₂_eq_eval_map]
    convert w153517 (((4 : ℕ) : ℝ) • b) hb using 2
    congr 1
    funext o
    rcases o with _ | k <;> rfl

end w595962.v274497
