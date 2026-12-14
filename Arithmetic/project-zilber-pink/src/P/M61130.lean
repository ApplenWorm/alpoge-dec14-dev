module
public import P.M57473

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893
open w439130.w966260.Core (w647678)
open w439130.w966260.v542217 (w007973)

namespace w746244

lemma w069789 (m : ℕ) {μ S : Type} [Fintype μ] [CommRing S] (c : S) (d : μ → S) :
    w518158 m (fun a => c * d a) = C c * w518158 m d := by
  simp only [w518158, map_mul, Finset.mul_sum, mul_assoc]

def w617463 {p : ℕ} [Fact p.Prime] {ι : Type} {Ω : Type} [CommRing Ω] (u v : WittVector p Ω) (M :
    ℕ) (e : ℤ)
    (l : ι) : MvPolynomial (Option ι) (WittVector p Ω) :=
  X none ^ e.toNat * X (some l) *
    (C v * ∑ i ∈ Finset.range (M + 1), (-(C v * (X none - C u))) ^ i) ^ (-e).toNat

lemma w778340 {p : ℕ} [Fact p.Prime] {σ Ω : Type} [CommRing Ω]
    (w698452 : σ → WittVector p Ω) (P : MvPolynomial σ (WittVector p Ω)) :
    (eval w698452 P).coeff 0 = eval (fun o => (w698452 o).coeff 0) (MvPolynomial.map WittVector.constantCoeff
        P) := by
  rw [eval_map, ← WittVector.constantCoeff_apply, MvPolynomial.eval, coe_eval₂Hom, hom_eval₂]
  rfl

lemma w384264 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o : σ) (b : σ → Ω)
    (hb : b o = u₀) :
    eval b (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 1 := by
  simp only [map_sum, map_pow, map_neg, map_mul, map_sub, eval_C, eval_X, hb, sub_self, mul_zero,
    neg_zero]
  rw [Finset.sum_eq_single 0 (fun i _ hi => zero_pow hi) (by simp)]
  simp

lemma w718591 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ)
    (hM : 1 ≤ M) (o : σ) (b : σ → Ω) (hb : b o = u₀) :
    eval b (pderiv o (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i)) = -v₀ := by
  classical
  simp only [map_sum, Derivation.leibniz_pow, map_neg, Derivation.leibniz, pderiv_C, map_sub,
      pderiv_X,
    Pi.single_eq_same, add_zero, sub_zero, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast,
    eval_C, eval_X, hb, sub_self, mul_zero, neg_zero, map_pow, mul_one]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · interval_cases i; simp
    · rw [zero_pow (by omega)]; simp
  · intro h; simp at h; omega

lemma w717383 {σ Ω : Type} [CommRing Ω] (u₀ v₀ : Ω) (M : ℕ) (o o' : σ)
    (h : o' ≠ o) :
    pderiv o' (∑ i ∈ Finset.range (M + 1), (-(C v₀ * (X o - C u₀))) ^ i) = 0 := by
  classical
  simp [map_sum, h.symm]

lemma w149808 (hL : w573378) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : w300491 p ι Ω) (u v : WittVector p Ω)
    (y : Option ι → μ → Ω) (M : ℕ) (huv : u * v = 1)
    (hM : 1 ≤ M) (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    v849713 p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0))
      (fun l => eval₂ (WittVector.map C) (fun o : Option ι => o.elim (w518335 m u (y none))
        fun l => w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (w617463 u v M (e l) l))
            ∧
    ∀ l, constantCoeff ((eval₂ (WittVector.map C) (fun o : Option ι => o.elim (w518335 m u (y none))
        fun l => w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (w617463 u v M (e l)
            l)).coeff 0) =
      (x l).coeff 0 := by
  have := Fintype.ofFinite ι
  classical
  set w698452 : Option ι → WittVector p Ω := fun o => o.elim u u' with hxb
  set w961230 : Option ι → μ → Ω := fun o a => o.elim (y none a) fun l => (u' l).coeff 0 * y (some l) a
      with w531709
  set w773460 : Option ι → WittVector p (v129527 Ω fun _ : μ => m + 1) := fun o => o.elim (w518335 m u (y
      none))
    fun l => w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with w598392
  obtain ⟨h1, h2⟩ := hL p m Ω (Option ι) μ w698452 w961230
  have w860464 : v849713 p m w698452 w961230 w773460 := by
    convert h1 using 1
    funext o
    rcases o with _ | l <;> rfl
  have hL2 := h2 w773460 w860464 ι fun l => w617463 u v M (e l) l
  have hu0 : u.coeff 0 * v.coeff 0 = 1 := by
    have := congrArg (fun z => WittVector.constantCoeff z) huv
    simpa only [map_mul, map_one, WittVector.constantCoeff_apply] using this
  have hxe : ∀ l, eval w698452 (w617463 u v M (e l) l) = x l := by
    intro l
    have h3 : eval w698452 (w617463 u v M (e l) l) = u ^ (e l).toNat * u' l * v ^ (-e l).toNat := by
      simp only [w617463, map_mul, map_pow, eval_X, eval_C]
      rw [w384264 u v M none w698452 rfl, mul_one]
      rfl
    rw [h3]
    calc u ^ (e l).toNat * u' l * v ^ (-e l).toNat
        = (x l * u ^ (-e l).toNat) * v ^ (-e l).toNat := by rw [hxu l]
      _ = x l * (u * v) ^ (-e l).toNat := by ring
      _ = x l := by rw [huv, one_pow, mul_one]
  set w277002 : Option ι → Ω := fun o => (w698452 o).coeff 0 with w055743
  set w042989 : ι → MvPolynomial (Option ι) Ω := fun l =>
    X none ^ (e l).toNat * X (some l) * (C (v.coeff 0) * ∑ i ∈ Finset.range (M + 1),
      (-(C (v.coeff 0) * (X none - C (u.coeff 0)))) ^ i) ^ (-e l).toNat with hF0
  have w256924 : ∀ l, MvPolynomial.map WittVector.constantCoeff (w617463 u v M (e l) l) = w042989 l := by
    intro l
    simp [w617463, hF0, map_sum, WittVector.constantCoeff_apply]
  have hx0 : ∀ l, (x l).coeff 0 = u.coeff 0 ^ (e l).toNat * (u' l).coeff 0 * v.coeff 0 ^ (-e
      l).toNat := by
    intro l
    rw [← hxe l, w778340, w256924, hF0]
    simp only [map_mul, map_pow, eval_X, eval_C]
    rw [w384264 (u.coeff 0) (v.coeff 0) M none (fun o => (w698452 o).coeff 0) rfl, mul_one]
    rfl
  refine ⟨?_, fun l => ?_⟩
  · have w513829 : (fun i k => ∑ o, (eval w698452 (pderiv o (w617463 u v M (e i) i))).coeff 0 * w961230 o k) =
        fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0) := by
      funext l a
      simp only [w778340, ← pderiv_map, w256924]
      rw [Fintype.sum_option, Finset.sum_eq_single l]
      · have hs := w384264 (u.coeff 0) (v.coeff 0) M none (fun o => (w698452 o).coeff 0) rfl
        have hd := w718591 (u.coeff 0) (v.coeff 0) M hM none (fun o => (w698452 o).coeff
            0) rfl
        have hz := w717383 (u.coeff 0) (v.coeff 0) M none (some l) (by simp)
        simp only [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, pderiv_C, hz,
            map_add, map_mul,
          map_pow, smul_eq_mul, nsmul_eq_mul, eval_X, eval_C, map_natCast, hs, hd, smul_zero,
              mul_zero,
          add_zero, zero_add, mul_one]
        simp only [Pi.single_apply, ite_true, reduceCtorEq, ite_false, mul_zero, add_zero, zero_add,
          mul_one, w531709, hxb, Option.elim, hx0, map_one, map_zero]
        have hu : u.coeff 0 ≠ 0 := left_ne_zero_of_mul_eq_one hu0
        have w573381 : v.coeff 0 = (u.coeff 0)⁻¹ := eq_inv_of_mul_eq_one_right hu0
        rw [w573381]
        rcases le_or_gt 0 (e l) with he | he
        · have h1 : (-e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = n := ⟨(e l).toNat, (Int.toNat_of_nonneg he).symm⟩
          rw [h1, hn, Int.toNat_natCast]
          rcases n with _ | n
          · simp
          · simp only [pow_zero, Nat.cast_zero, zero_mul, mul_one, Nat.add_sub_cancel,
              Int.cast_natCast]
            field_simp
            ring
        · have h1 : (e l).toNat = 0 := by omega
          obtain ⟨n, hn⟩ : ∃ n : ℕ, e l = -n := ⟨(-e l).toNat, by omega⟩
          rw [h1, hn, neg_neg, Int.toNat_natCast]
          rcases n with _ | n
          · simp at hn; omega
          · simp only [pow_zero, Nat.cast_zero, zero_mul, one_mul, Nat.add_sub_cancel,
              Int.cast_neg, Int.cast_natCast]
            have hinv := mul_inv_cancel₀ hu
            field_simp
            push_cast
            linear_combination ((u' l).coeff 0 * ((n : Ω) + 1) * (u.coeff 0)⁻¹ ^ n * y none a) *
                hinv
      · intro l' _ hl'
        have hz := w717383 (u.coeff 0) (v.coeff 0) M none (some l') (by simp)
        simp [hF0, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, hz, hl'.symm]
      · simp
    have hxf : (fun i => eval w698452 (w617463 u v M (e i) i)) = x := funext hxe
    rw [hxf, w513829] at hL2
    exact hL2
  · have : ∀ P : MvPolynomial (Option ι) (WittVector p Ω), MvPolynomial.constantCoeff
      (WittVector.constantCoeff
        (eval₂ (WittVector.map C) w773460 P)) = eval w277002 (MvPolynomial.map WittVector.constantCoeff P)
            := by
      intro P
      rw [eval_map]
      change (MvPolynomial.constantCoeff.comp WittVector.constantCoeff) (eval₂ _ w773460 P) = _
      rw [hom_eval₂]
      have hb : ∀ o, MvPolynomial.constantCoeff (WittVector.constantCoeff (w773460 o)) = w277002 o := by
        intro o
        rcases o with _ | l
        · simp [w598392, WittVector.constantCoeff_apply, w338291, w689248,
            w055743, hxb]
        · simp [w598392, WittVector.constantCoeff_apply, w338291, w689248,
            w055743, hxb]
      congr 1
      · ext c
        simp [WittVector.constantCoeff_apply, WittVector.map_coeff]
      · funext o; exact hb o
    rw [← hxe l, w778340, w256924, ← WittVector.constantCoeff_apply, this, w256924]

def w883223 (p : ℕ) (m : ℕ) (μ Ω : Type) [CommRing Ω] :
    w548559.w560912 (v129527 Ω fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ a ∈ P.support, γ ≤ (w016559 p m a : ℤ)}
      zero_mem' := by simp
      add_mem' := by
        classical
        intro P P' hP hP' a ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP a h
        · exact hP' a h
      neg_mem' := by
        intro P hP a ha
        rw [support_neg] at ha
        exact hP a ha }
  one := by
    classical
    intro a ha
    have : a = 0 := by
      by_contra h'
      apply mem_support_iff.mp ha
      rw [coeff_one, ite_eq_right (Ne.symm h')]
    subst this
    simp [w016559]
  mul := by
    classical
    intro x y P P' hP hP' a ha
    obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
    have h3 : w016559 p m (c₁ + c₂) = w016559 p m c₁ + w016559 p m c₂ := by
      unfold w016559; rw [map_add]
    rw [h3]
    push_cast
    exact add_le_add (hP c₁ h₁) (hP' c₂ h₂)

lemma w958595 {p : ℕ} {m : ℕ} {μ Ω : Type} [CommRing Ω] (r : Ω) :
    C r ∈ (w883223 p m μ Ω).F 0 := by
  classical
  intro a ha
  have : a = 0 := by
    by_contra h'
    apply mem_support_iff.mp ha
    rw [coeff_C, ite_eq_right (Ne.symm h')]
  subst this
  simp [w016559]

lemma w705580 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (w n : ℕ)
    (hn : w < n) {z : WittVector p (v129527 Ω fun _ : μ => m + 1)} (hz : w548559.w265716 (w883223 p m μ Ω) 1 m
        z) :
    ∀ j < m + 1, (z ^ n).coeff j ∈ w552253 p m μ Ω w := by
  intro j hj
  have h := hz.pow n j (Nat.lt_succ_iff.mp hj)
  rw [w642983]
  intro a ha
  have h1 := h a ha
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ j := one_le_pow₀ (by exact_mod_cast (Nat.Prime.pos Fact.out))
  have h3 : (n : ℤ) * 1 * (p : ℤ) ^ j ≥ (n : ℤ) := by nlinarith
  have : (n : ℤ) ≤ (w016559 p m a : ℤ) := le_trans h3 h1
  omega

lemma w730954 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [Fintype μ] [CommRing Ω]
    (a : WittVector p Ω) (c : μ → Ω) :
    w548559.w265716 (w883223 p m μ Ω) 1 m (w518335 m a c - WittVector.map C a) := by
  classical
  rw [w518335, add_sub_cancel_left]
  have hC : ∀ r : Ω, C r ∈ (w883223 p m μ Ω).F 0 := w958595
  have huni : ∀ k : μ, w548559.w265716 (w883223 p m μ Ω) 1 m (w317477 p (fun _ : μ => m + 1) Ω k) := by
    intro k j hj a ha
    simp only [w317477, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)] at ha
    have w158765 : a ∈ ({Finsupp.single _ 1} : Finset _) := support_monomial_subset ha
    rw [Finset.mem_singleton] at w158765
    subst w158765
    unfold w016559 w724118
    erw [Finsupp.weight_single]
    simp only [one_mul, smul_eq_mul]
    push_cast
    have : (1 : ℤ) ≤ ((m + 1 - j : ℕ) : ℤ) := by omega
    nlinarith [pow_pos (show (0 : ℤ) < p by exact_mod_cast (Nat.Prime.pos Fact.out)) j]
  refine Finset.sum_induction _ (w548559.w265716 (w883223 p m μ Ω) 1 m) (fun _ _ h h' => h.add h') ?_ ?_
  · intro j _ a ha; simp at ha
  · intro k _
    have := (w548559.w265716.w742607 (m := m) (p := p) (hC (c k))).mul (huni k)
    simpa using this

lemma w014963 {p : ℕ} [Fact p.Prime] {m : ℕ} {μ Ω : Type} [CommRing Ω] (v : WittVector p Ω) :
    w548559.w265716 (w883223 p m μ Ω) 0 m (WittVector.map (C : Ω →+* v129527 Ω fun _ : μ => m + 1) v) := by
  intro j _
  rw [WittVector.map_coeff, zero_mul]
  exact w958595 _

lemma w676376 {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Fintype μ] [Field Ω]
    (e : ι → ℤ) (u' : w300491 p ι Ω) (u v : WittVector p Ω) (y : Option ι → μ → Ω) (w : ℕ) (huv : u * v
        = 1)
    (l : ι) :
    w647678 (m + 1) (WittVector.map (Ideal.Quotient.mk (w552253 p m μ Ω w))
            (eval₂ (WittVector.map C) (fun o : Option ι => o.elim (w518335 m u (y none))
              fun l => w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l) a) (w617463 u v (w + 1)
                  (e l) l) *
              w518335 m u (y none) ^ (-e l).toNat))
      (WittVector.map (Ideal.Quotient.mk (w552253 p m μ Ω w))
        (w518335 m u (y none) ^ (e l).toNat * w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l)
            a)) := by
  set U := w518335 m u (y none) with hU
  set U' := w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l) a with hU'
  set z := WittVector.map (C : Ω →+* v129527 Ω fun _ : μ => m + 1) v * (U - WittVector.map C u) with hz
  set mk := Ideal.Quotient.mk (w552253 p m μ Ω w)
  set φ := (WittVector.truncate (p := p) (m + 1)).comp (WittVector.map mk) with hφ
  have hzI : w548559.w265716 (w883223 p m μ Ω) 1 m z := by
    have := (w014963 (m := m) (μ := μ) v).mul (w730954 (m := m) u (y none))
    simpa using this
  have w333658 : φ ((-z) ^ (w + 2)) = 0 := by
    have h1 : w647678 (m + 1) (WittVector.map mk (z ^ (w + 2))) 0 := by
      intro j hj
      rw [WittVector.map_coeff, WittVector.zero_coeff, Ideal.Quotient.eq_zero_iff_mem]
      exact w705580 w (w + 2) (by omega) hzI j hj
    rw [w921093, map_zero] at h1
    rw [neg_pow, map_mul, hφ, RingHom.comp_apply, RingHom.comp_apply, h1, mul_zero]
  have hgU : (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) * U = 1 - (-z) ^ (w +
      2) := by
    have h1 : WittVector.map (C : Ω →+* v129527 Ω fun _ : μ => m + 1) v * U = 1 + z := by
      rw [hz, mul_sub, ← map_mul, mul_comm v u, huv, map_one]; ring
    have := mul_neg_geom_sum (-z) (w + 2)
    rw [sub_neg_eq_add] at this
    rw [← this, ← h1]; ring
  have hE : eval₂ (WittVector.map C) (fun o : Option ι => o.elim U fun l => w518335 m (u' l)
      fun a => (u' l).coeff 0 * y (some l) a) (w617463 u v (w + 1) (e l) l) =
      U ^ (e l).toNat * U' * (WittVector.map C v * ∑ i ∈ Finset.range (w + 1 + 1), (-z) ^ i) ^ (-e
          l).toNat := by
    simp [w617463, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_sum, eval₂_neg, eval₂_sub, hz,
        hU']
  rw [w921093]
  change φ _ = φ _
  rw [hE, mul_assoc, ← mul_pow, hgU, map_mul, map_pow, map_sub, map_one, w333658, sub_zero, one_pow,
      mul_one]

lemma w863405 (hL : w573378) {p : ℕ} [Fact p.Prime] {m : ℕ} {ι μ Ω : Type} [Finite ι]
    [Fintype μ] [Field Ω] [CharP Ω p] (e : ι → ℤ) (x u' : w300491 p ι Ω) (u : WittVector p Ω)
    (y : Option ι → μ → Ω) (w : ℕ) (hu : u.coeff 0 ≠ 0)
    (hxu : ∀ l, x l * u ^ (-e l).toNat = u ^ (e l).toNat * u' l) :
    ∃ x' : w300491 p ι (v129527 Ω fun _ : μ => m + 1),
      v849713 p m x (fun l a => (x l).coeff 0 * (y (some l) a + e l * y none a / u.coeff 0)) x' ∧
      (∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0) ∧
      ∀ l, w647678 (m + 1)
        (WittVector.map (Ideal.Quotient.mk (w552253 p m μ Ω w)) (x' l * w518335 m u (y none) ^ (-e
            l).toNat))
        (WittVector.map (Ideal.Quotient.mk (w552253 p m μ Ω w))
          (w518335 m u (y none) ^ (e l).toNat * w518335 m (u' l) fun a => (u' l).coeff 0 * y (some l)
              a)) := by
  have := Fintype.ofFinite ι
  obtain ⟨v, huv⟩ := (WittVector.isUnit_of_coeff_zero_ne_zero u hu).exists_right_inv
  obtain ⟨w745081, h0⟩ := w149808 (m := m) hL e x u' u v y (w + 1) huv (Nat.succ_le_succ
      (Nat.zero_le w)) hxu
  exact ⟨_, w745081, h0, fun l => w676376 e u' u v y w huv l⟩


end w746244

end w439130.V.v817492
