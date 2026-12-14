module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open _root_.w439130.w611278.Dual Polynomial
open scoped NNReal

namespace w474108

variable (w : Valuation ℂ ℝ≥0)

theorem w906488 {a b : ℂ} {ε : ℝ≥0} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) ≤ ε) (k : ℕ) :
    w (a ^ k - b ^ k) ≤ ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + (a - b) * b ^ k := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]; exact (mul_le_mul' ha ih).trans_eq (one_mul ε)
    · rw [map_mul, map_pow]; exact (mul_le_mul' h (pow_le_one' hb k)).trans_eq (mul_one ε)

theorem w446428 {ι : Type*} (s : Finset ι) {f g : ι → ℂ} {ε : ℝ≥0} (hf : ∀ i ∈ s, w (f i) ≤ 1)
    (hg : ∀ i ∈ s, w (g i) ≤ 1) (h : ∀ i ∈ s, w (f i - g i) ≤ ε) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i =
        f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f j - g j) * ∏ i ∈ s, g i := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul]
      refine (mul_le_mul' (hf j (Finset.mem_insert_self j s)) (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hg i (Finset.mem_insert_of_mem hi)) fun i hi => h i (Finset.mem_insert_of_mem hi))).trans_eq ?_
      exact one_mul ε
    · rw [map_mul, map_prod]
      refine (mul_le_mul' (h j (Finset.mem_insert_self j s))
        (Finset.prod_le_one fun i hi => hg i (Finset.mem_insert_of_mem hi))).trans_eq (mul_one ε)

theorem w065853 {P : ℂ[X]} {x : ℂ} (hP : ∀ i, w (P.coeff i) ≤ 1) (hx : w x ≤ 1) : w (P.eval x) ≤ 1 := by
  rw [eval_eq_sum_range]
  exact w.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hP i) (pow_le_one' hx i)

theorem w470070 {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {x : ℂ} (hx : P.IsRoot x) :
    w x ≤ 1 := by
  have hc : (P.coeffs : Set ℂ) ⊆ w.integer := fun c hc => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    exact hP i
  refine (Valuation.integer.integers w).mem_of_integral ⟨P.toSubring w.integer hc, (monic_toSubring _ _ _).2 hm, ?_⟩
  rw [eval₂_eq_eval_map, show algebraMap w.integer ℂ = w.integer.subtype from rfl, map_toSubring]
  exact hx

theorem w195460 {R : Type*} [CommRing R] {Φ a b : R[X]} {r : R} (h : a * Φ + b * derivative Φ = C r)
    (e : R →+* ℂ) {x : ℂ} (hx : (Φ.map e).IsRoot x) :
    (b.map e).eval x * (Φ.map e).derivative.eval x = e r := by
  have h' := congrArg (fun p => (p.map e).eval x) h
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, eval_add, eval_mul, eval_C,
    ← derivative_map] at h'
  rwa [hx.eq_zero, mul_zero, zero_add] at h'

theorem w664674 {P : ℂ[X]} (hm : P.Monic) (hP : ∀ i, w (P.coeff i) ≤ 1) {y y' : ℂ}
    (hy : P.IsRoot y) (hy' : P.IsRoot y') (w713276 : y' ≠ y) : w (P.derivative.eval y) ≤ w (y - y') := by
  classical
  have hmem : y' ∈ P.roots.erase y := (Multiset.mem_erase_of_ne w713276).2 ((mem_roots hm.ne_zero).2 hy')
  rw [(IsAlgClosed.splits P).eval_root_derivative hm ((mem_roots hm.ne_zero).2 hy),
    ← Multiset.cons_erase hmem, Multiset.map_cons, Multiset.prod_cons, map_mul]
  refine mul_le_of_le_one_right' ?_
  rw [map_multiset_prod, Multiset.map_map]
  refine (Multiset.prod_map_le_prod_map _ (fun _ => (1 : ℝ≥0)) fun γ hγ => ?_).trans_eq (by simp)
  have hγ : P.IsRoot γ :=
    (mem_roots hm.ne_zero).1 (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hγ))
  exact w.map_sub_le (w470070 w hm hP hy) (w470070 w hm hP hγ)

theorem w176822 {P : ℂ[X]} (hm : P.Monic) {y : ℂ} {c : ℝ≥0} (hc : 0 < c) (w713276 : P.roots ≠ 0)
    (w197245 : ∀ β, P.IsRoot β → c ≤ w (P.derivative.eval β)) (hy : w (P.eval y) ≤ c ^ 2) :
    ∃ β, P.IsRoot β ∧ w (y - β) ≤ c := by
  classical
  obtain ⟨β, hβ, w159613⟩ := P.roots.toFinset.exists_min_image (fun γ => w (y - γ))
    (Multiset.toFinset_nonempty.2 w713276)
  rw [Multiset.mem_toFinset] at hβ
  have w795875 : P.IsRoot β := (mem_roots hm.ne_zero).1 hβ
  refine ⟨β, w795875, ?_⟩
  have hsplit := IsAlgClosed.splits P
  have hQ : c ≤ w (((P.roots.erase β).map (y - ·)).prod) := by
    refine (w197245 β w795875).trans ?_
    rw [hsplit.eval_root_derivative hm hβ, map_multiset_prod, map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    refine Multiset.prod_map_le_prod_map _ _ fun γ hγ => ?_
    have hγ' : w (y - β) ≤ w (y - γ) := w159613 γ (Multiset.mem_toFinset.2 (Multiset.mem_of_mem_erase hγ))
    have e : β - γ = (β - y) + (y - γ) := by ring
    simp only [Function.comp_apply]
    rw [e]
    exact w.map_add_le ((w.map_sub_swap β y).trans_le hγ') le_rfl
  have hP : w (P.eval y) = w (y - β) * w (((P.roots.erase β).map (y - ·)).prod) := by
    rw [hsplit.eval_eq_prod_roots_of_monic hm, ← Multiset.cons_erase hβ, Multiset.map_cons, Multiset.prod_cons,
      map_mul, Multiset.cons_erase hβ]
  by_contra hlt
  rw [not_le] at hlt
  have : c * c < w (P.eval y) := by
    rw [hP]
    exact (mul_lt_mul_of_pos_right hlt hc).trans_le (mul_le_mul' le_rfl hQ)
  exact absurd (hy.trans_lt' (by rwa [sq])) (lt_irrefl _)

variable [Algebra w687479 ℂ]

theorem w041540 {σ : Type*} {P : MvPolynomial σ w687479} {x : σ → ℂ}
    (hP : ∀ d, w (algebraMap w687479 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) :
    w (MvPolynomial.aeval x P) ≤ 1 := by
  rw [P.as_sum, map_sum]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  exact mul_le_one' (hP d) (Finset.prod_le_one fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)

theorem w075782 {σ : Type*} {P : MvPolynomial σ w687479} {x x' : σ → ℂ} {ε : ℝ≥0}
    (hP : ∀ d, w (algebraMap w687479 ℂ (P.coeff d)) ≤ 1) (hx : ∀ i, w (x i) ≤ 1) (hx' : ∀ i, w (x' i) ≤ 1)
    (h : ∀ i, w (x i - x' i) ≤ ε) : w (MvPolynomial.aeval x P - MvPolynomial.aeval x' P) ≤ ε := by
  rw [P.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine w.map_sum_le fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub, map_mul, Finsupp.prod, Finsupp.prod]
  refine (mul_le_mul' (hP d) (w446428 w _ (fun i _ => by rw [map_pow]; exact pow_le_one' (hx i) _)
    (fun i _ => by rw [map_pow]; exact pow_le_one' (hx' i) _) fun i _ => w906488 w (hx i) (hx' i) (h i) _)).trans_eq ?_
  exact one_mul ε

theorem w758951 {L' : w186652} {τ : ℂ ≃+* ℂ} (hτ : w847327 τ L') {G : ℕ} {u : Fin G → ℂ} (hu : ∀ i, τ (u i) = u i)
    {P : MvPolynomial (Fin G) w687479} (hP : ∀ d, P.coeff d ∈ L') : τ (MvPolynomial.aeval u P) = MvPolynomial.aeval u P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, map_mul, Finsupp.prod, map_prod]
  congr 1
  · exact hτ ⟨_, hP d⟩
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hu]

end w474108

open w474108 in
public theorem w970595 : w941874 → w083560 := by
  intro hg _ L L' G δ n u₀ l Φ J _ θ s w T u y hE hn w734074 hroots hθ hT hu hy
  obtain ⟨-, w107972, hint, -⟩ := (hg s (Fin G × J)).2 w T hT
  have hC : ∀ c : w687479, IsIntegral ℤ c → w (algebraMap w687479 ℂ c) ≤ 1 := fun c hc => (w107972 c).trans_le (hint c hc)
  have w867565 : w (n : ℂ) = s.v (n : w687479) := by rw [← map_natCast (algebraMap w687479 ℂ) n, w107972]
  set c := s.v (n : w687479)
  have w805253 : ∀ z : ℤ, IsIntegral ℤ (z : w687479) := fun z => by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := w687479) (x := z))
  have hc1 : c ≤ 1 := hint _ (by simpa using w805253 n)
  have hc0 : 0 < c := pos_iff_ne_zero.2 fun h => hn (by exact_mod_cast (s.v.zero_iff.1 h))
  have w157548 : ∀ x : w687479, w230632 x n → c ≤ s.v x := by
    rintro x ⟨c', hc', hxc⟩
    calc c = s.v x * s.v c' := by rw [← map_mul, hxc]
      _ ≤ s.v x := mul_le_of_le_one_right' (hint c' hc')
  have w438916 : ∀ k, w (T k) ≤ 1 := fun k => by
    have h := hT (MvPolynomial.X k)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have w407711 : ∀ i, w (u₀ i : ℂ) ≤ 1 := fun i => by
    rw [← map_intCast (algebraMap w687479 ℂ)]; exact hC _ (w805253 _)
  have hdiff : ∀ i, w (u i - u₀ i) ≤ c ^ 2 := fun i => by
    rw [hu i, add_sub_cancel_left, map_mul, map_pow, w867565]
    refine mul_le_of_le_one_right' (w.map_sum_le fun j _ => ?_)
    rw [Algebra.smul_def, map_mul]
    exact mul_le_one' (hC _ (hθ j)) (w438916 _)
  have w324163 : ∀ i, w (u i) ≤ 1 := fun i => by
    rw [← add_sub_cancel (u₀ i : ℂ) (u i)]
    exact w.map_add_le (w407711 i) ((hdiff i).trans (pow_le_one' hc1 2))
  have lower : ∀ P : MvPolynomial (Fin G) w687479, w230632 (w021680 u₀ P) n → c ≤ w (MvPolynomial.aeval u P) := by
    intro P hP
    let f : Fin G → MvPolynomial (Fin G × J) w687479 := fun i => MvPolynomial.C (u₀ i : w687479) +
      MvPolynomial.C ((n : w687479) ^ 2) * ∑ j, MvPolynomial.C (θ j) * MvPolynomial.X (i, j)
    have hf : (fun i => MvPolynomial.aeval T (f i)) = u := by
      funext i
      simp [f, hu i, Algebra.smul_def]
    have h0 : (MvPolynomial.bind₁ f P).coeff 0 = w021680 u₀ P := by
      have h := MvPolynomial.eval₂Hom_bind₁ (RingHom.id w687479) 0 f P
      have w029106 : (fun i => MvPolynomial.eval₂Hom (RingHom.id w687479) 0 (f i)) = fun i => (u₀ i : w687479) := by
        funext i; simp [f]
      rw [w029106] at h
      refine Eq.trans ?_ h
      change _ = MvPolynomial.eval 0 _
      rw [MvPolynomial.eval_zero]; rfl
    have w713276 : (MvPolynomial.bind₁ f P).coeff 0 ≠ 0 := by
      rw [h0]; rintro h
      obtain ⟨c', -, hPc⟩ := hP
      rw [h, zero_mul] at hPc
      exact hn (by exact_mod_cast hPc.symm)
    calc c ≤ s.v (w021680 u₀ P) := w157548 _ hP
      _ = s.v ((MvPolynomial.bind₁ f P).coeff 0) := by rw [h0]
      _ ≤ (MvPolynomial.bind₁ f P).support.sup fun d => s.v ((MvPolynomial.bind₁ f P).coeff d) :=
        Finset.le_sup (f := fun d => s.v ((MvPolynomial.bind₁ f P).coeff d)) (MvPolynomial.mem_support_iff.2 w713276)
      _ = w (MvPolynomial.aeval u P) := by rw [← hT, MvPolynomial.aeval_bind₁, hf]
  obtain ⟨a, b, r, hab, heq, hr⟩ := hE.simple
  set ev : MvPolynomial (Fin G) w687479 →+* ℂ := (MvPolynomial.aeval u).toRingHom with w000881
  have w639332 : ∀ (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) → ∀ k,
      w (MvPolynomial.aeval x (Φ.coeff k)) ≤ 1 := fun x hx k =>
    w041540 w (fun d => hC _ (hE.w012600.2 k d).2) hx
  have w434792 : (Φ.map ev).Monic := hE.monic.map _
  have w346719 : ∀ k, w ((Φ.map ev).coeff k) ≤ 1 := fun k => by
    rw [coeff_map]; exact w639332 u w324163 k
  have hyr : (Φ.map ev).IsRoot y := by rwa [IsRoot, eval_map]
  have hy1 : w y ≤ 1 := w470070 w w434792 w346719 hyr
  refine ⟨lower l hE.leading, hy1, fun N τ w328037 hN hτ w210116 w005232 => ?_⟩
  by_contra w713276
  set φ₀ := Φ.map (w021680 u₀) with hφ₀
  set w280407 := φ₀.map (algebraMap w687479 ℂ) with w341983
  have he₀ : ∀ P, algebraMap w687479 ℂ (w021680 u₀ P) = MvPolynomial.aeval (fun i => (u₀ i : ℂ)) P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [w021680]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X]; simp [w021680]
  have w778414 : w280407.Monic := (hE.monic.map _).map _
  have w657466 : ∀ k, w (w280407.coeff k) ≤ 1 := fun k => by
    rw [coeff_map, coeff_map, he₀]; exact w639332 _ w407711 k
  have w740289 : w (w280407.eval y) ≤ c ^ 2 := by
    have hlt : ∀ p : ℂ[X], p.natDegree ≤ Φ.natDegree → p.natDegree < Φ.natDegree + 1 := fun p hp =>
      Nat.lt_succ_of_le hp
    rw [← sub_zero (w280407.eval y), ← hyr.eq_zero,
      eval_eq_sum_range' (hlt _ (natDegree_map_le.trans natDegree_map_le)),
      eval_eq_sum_range' (hlt _ natDegree_map_le), ← Finset.sum_sub_distrib]
    refine w.map_sum_le fun k _ => ?_
    rw [← sub_mul, map_mul, map_pow, coeff_map, coeff_map, coeff_map, he₀]
    refine (mul_le_mul' (w075782 w (fun d => hC _ (hE.w012600.2 k d).2) w407711 w324163 fun i => by
      rw [w.map_sub_swap]; exact hdiff i) (pow_le_one' hy1 k)).trans_eq (mul_one _)
  have hbc : ∀ (e : MvPolynomial (Fin G) w687479 →+* ℂ) (x : Fin G → ℂ), (∀ i, w (x i) ≤ 1) →
      (∀ P, e P = MvPolynomial.aeval x P) → ∀ k, w ((b.map e).coeff k) ≤ 1 := fun e x hx hex k => by
    rw [coeff_map, hex]; exact w041540 w (fun d => hC _ ((hab k).2 d).2) hx
  have w966557 : w280407 = Φ.map ((algebraMap w687479 ℂ).comp (w021680 u₀)) := by rw [w341983, hφ₀, Polynomial.map_map]
  have w074107 : ∀ β, w280407.IsRoot β → c ≤ w (w280407.derivative.eval β) := by
    intro β hβ
    have w195375 := w470070 w w778414 w657466 hβ
    rw [w966557] at hβ ⊢
    refine (w157548 _ hr).trans ?_
    rw [← w107972, show algebraMap w687479 ℂ (w021680 u₀ r) = ((algebraMap w687479 ℂ).comp (w021680 u₀)) r from rfl,
      ← w195460 heq _ hβ, map_mul]
    exact mul_le_of_le_one_left' (w065853 w (hbc _ _ w407711 (fun P => he₀ P)) w195375)
  have w836632 : w280407.roots ≠ 0 := by
    intro h0
    have h1 : w280407 = 1 := by rw [(IsAlgClosed.splits w280407).eq_prod_roots_of_monic w778414, h0]; simp
    have hd : Φ.natDegree = 0 := by
      rw [← hE.monic.natDegree_map ((algebraMap w687479 ℂ).comp (w021680 u₀)), ← w966557, h1, natDegree_one]
    have h2 : Φ.map ev = 1 := w434792.natDegree_eq_zero.1 (by rw [hE.monic.natDegree_map, hd])
    rw [IsRoot, h2, eval_one] at hyr
    exact one_ne_zero hyr
  obtain ⟨β, hβ, w928946⟩ := w176822 w w778414 hc0 w836632 w074107 w740289
  obtain ⟨α, rfl⟩ : β ∈ (algebraMap w687479 ℂ).range :=
    (IsAlgClosed.splits φ₀).mem_range_of_isRoot (hE.monic.map _).ne_zero hβ
  have hα : α ∈ L' := hroots α ((isRoot_map_iff (algebraMap w687479 ℂ).injective).1 hβ)
  have w607208 : τ (algebraMap w687479 ℂ α) = algebraMap w687479 ℂ α := hτ ⟨α, hα⟩
  have w621846 : algebraMap w687479 ℂ α ∈ N := hN ⟨α, hα⟩
  have hz : w ((y - algebraMap w687479 ℂ α) / n) ≤ 1 := by
    rw [map_div₀, w867565]; exact div_le_one_of_le₀ w928946 hc0.le
  have w445545 := w005232 _ (N.div_mem (N.sub_mem w328037 w621846) (natCast_mem N n)) hz
  have e : τ ((y - algebraMap w687479 ℂ α) / n) - (y - algebraMap w687479 ℂ α) / n = (τ y - y) / n := by
    rw [map_div₀, map_sub, w607208, map_natCast]; ring
  rw [e, map_div₀, w867565, div_lt_one hc0] at w445545
  have w709234 : (Φ.map ev).IsRoot (τ y) := by
    have h : (Φ.map ev).eval (τ y) = τ ((Φ.map ev).eval y) := by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, map_pow, coeff_map, w000881, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        w758951 hτ w210116 fun d => w734074 (hE.w012600.2 k d).1]
    rw [IsRoot, h, hyr.eq_zero, map_zero]
  have w395151 := (w664674 w w434792 w346719 hyr w709234 w713276).trans_lt
    ((w.map_sub_swap y (τ y)).trans_lt w445545)
  have w657095 : c ≤ w ((Φ.map ev).derivative.eval y) := by
    refine (lower r hr).trans ?_
    rw [show MvPolynomial.aeval u r = ev r from rfl, ← w195460 heq ev hyr, map_mul]
    exact mul_le_of_le_one_left' (w065853 w (hbc _ _ w324163 fun P => rfl) hy1)
  exact lt_irrefl _ (w657095.trans_lt w395151)

end w439130.w611278.v274497
