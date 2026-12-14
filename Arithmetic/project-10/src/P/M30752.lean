module
public import P.M10469
public import P.M20082

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130.w966260.Loc.w991617
open Polynomial NumberField IsDedekindDomain w439130.w966260.Core w439130.w966260.Loc

section Eval
variable {γ ι L : Type} [Field L] [CharZero L] (c : γ → ℤ) (t : ι → ℚ)

theorem w439312 : (algebraMap ℚ L).comp (w294026 c t) = w294026 c (fun l => (t l : L)) := by
  refine MvPolynomial.ringHom_ext (fun r => by simp [w294026]) (fun i => ?_)
  cases i <;> simp [w294026]

theorem w836545 (p : MvPolynomial (γ ⊕ ι) ℤ) : w294026 c (fun l => (t l : L)) p = ((w294026 c t p : ℚ) : L) := by
  rw [← w439312 c t, RingHom.comp_apply, eq_ratCast]

theorem w626982 (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) :
    (p.map (w294026 c t)).map (algebraMap ℚ L) = p.map (w294026 c (fun l => (t l : L))) := by
  rw [Polynomial.map_map, w439312]

theorem w669041 (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    (p.map (w294026 c t)).eval₂ (algebraMap ℚ L) y = w634623 c (fun l => (t l : L)) y p := by
  rw [eval₂_map, w439312]; rfl

theorem w868223 (p : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (y : L) :
    aeval y (p.map (w294026 c t)) = w634623 c (fun l => (t l : L)) y p := by
  rw [aeval_def, w669041]
end Eval

section Roots
variable {L : Type} [Field L] [DecidableEq L]

theorem v406706 {p : L[X]} (hm : p.Monic) (hs : p.Splits) (hn : p.roots.Nodup) :
    p = ∏ a : p.roots.toFinset, (X - C (a : L)) := by
  have e : (∏ a : p.roots.toFinset, (X - C (a : L))) = ∏ a ∈ p.roots.toFinset, (X - C a) :=
    Finset.prod_coe_sort p.roots.toFinset (fun a : L => (X - C a : L[X]))
  rw [e, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hn]
  exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (splits_iff_card_roots.1 hs)).symm

theorem w537473 {p : L[X]} (hp : p ≠ 0) (h : ∀ a, p.IsRoot a → (derivative p).eval a ≠ 0) :
    p.roots.Nodup := by
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra hlt
  obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hp).1 (not_le.1 hlt)
  exact h a h1 h2

theorem w273410 (p : L[X]) : p.roots.toFinset.card ≤ p.natDegree :=
  (Multiset.toFinset_card_le _).trans (card_roots' p)
end Roots

section Val
variable {L : Type} [Field L] [NumberField L]

theorem w398225 (w : w682678 L) {x : L} (hx : IsIntegral ℤ x) : w.valuation L x ≤ 1 :=
  w.valuation_le_one (⟨x, hx⟩ : 𝓞 L)

theorem w112597 {K V : ℕ} (h : K ∣ V) {x : L} (hx : IsIntegral ℤ ((K : L) * x)) :
    IsIntegral ℤ ((V : L) * x) := by
  obtain ⟨m, rfl⟩ := h
  have := (isIntegral_natCast m : IsIntegral ℤ (m : L)).mul hx
  rw [Nat.cast_mul]
  convert this using 1
  ring

theorem w439304 {K N U : ℕ} (hU : 0 < U) {b d : L} (hd : d ≠ 0) (hb : IsIntegral ℤ ((K : L) * b))
    (hN : IsIntegral ℤ ((N : L) / ((U : L) * d))) : IsIntegral ℤ (((K * N : ℕ) : L) * (b / d)) := by
  have hU' : (U : L) ≠ 0 := Nat.cast_ne_zero.2 hU.ne'
  have := ((isIntegral_natCast U : IsIntegral ℤ (U : L)).mul hb).mul hN
  convert this using 1
  push_cast
  field_simp

theorem w216058 {w : w682678 L} {q N V : ℕ} (hw : Over w q) (hN : 0 < N) (hV : 0 < V) (w788802 : N ∣ V)
    {x : L} (hx : x ≠ 0) (w374197 : IsIntegral ℤ ((N : L) / x)) :
    w.valuation L ((q : L) ^ padicValNat q V) ≤ w.valuation L x := by
  have hle : padicValNat q N ≤ padicValNat q V := by
    rw [← Nat.factorization_def N hw.1, ← Nat.factorization_def V hw.1]
    exact (Nat.factorization_le_iff_dvd hN.ne' hV.ne').2 w788802 q
  have w094685 : w.valuation L (q : L) ≤ 1 := w398225 w (isIntegral_natCast q : IsIntegral ℤ (q : L))
  calc w.valuation L ((q : L) ^ padicValNat q V) = w.valuation L (q : L) ^ padicValNat q V := map_pow _ _ _
    _ ≤ w.valuation L (q : L) ^ padicValNat q N := pow_le_pow_right_of_le_one' w094685 hle
    _ = w.valuation L (N : L) := (w656846 hw hN.ne').symm
    _ = w.valuation L x * w.valuation L ((N : L) / x) := by rw [← map_mul, mul_div_cancel₀ _ hx]
    _ ≤ w.valuation L x := mul_le_of_le_one_right' (w398225 w w374197)

theorem w736268 {w : w682678 L} {u : L} (hu : IsIntegral ℤ u) (y : L) :
    w.valuation L (u * y) ≤ w.valuation L y := by
  rw [map_mul]; exact mul_le_of_le_one_left' (w398225 w hu)
end Val

section House
variable {L : Type} [Field L] [NumberField L]

theorem w114715 (x : L) (φ : L →+* ℂ) : ‖φ x‖ ≤ house x := norm_le_pi_norm (canonicalEmbedding L x) φ

theorem w174658 {x : L} {B : ℝ} (hB : 0 ≤ B) (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun φ => h φ

theorem w995031 (V : ℕ) (x : L) (φ : L →+* ℂ) : ‖φ ((V : L) * x)‖ = V * ‖φ x‖ := by
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]

theorem w173068 {V : ℕ} (hV : 0 < V) {x : L} {B : ℝ} (h : house ((V : L) * x) ≤ B)
    (φ : L →+* ℂ) : ‖φ x‖ ≤ B := by
  have h1 : ‖φ ((V : L) * x)‖ ≤ B := (w114715 _ φ).trans h
  rw [w995031] at h1
  have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  nlinarith [norm_nonneg (φ x)]

theorem w959883 {V : ℕ} {a b : ℝ} (w814983 : (V : ℝ) ≤ Real.exp a) {y : L} (φ : L →+* ℂ)
    (h : Real.exp (-b) ≤ ‖φ ((V : L) * y)‖) : Real.exp (-(b + a)) ≤ ‖φ y‖ := by
  rw [w995031] at h
  have h2 : Real.exp (-b) ≤ Real.exp a * ‖φ y‖ := h.trans (mul_le_mul_of_nonneg_right w814983 (norm_nonneg _))
  rw [neg_add, Real.exp_add]
  calc Real.exp (-b) * Real.exp (-a) ≤ Real.exp a * ‖φ y‖ * Real.exp (-a) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = ‖φ y‖ := by rw [mul_comm (Real.exp a), mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
end House

section Real

theorem w658942 {V : ℕ} (hV : 0 < V) {a : ℝ} (h : Real.log V ≤ a) : (V : ℝ) ≤ Real.exp a := by
  rw [← Real.exp_log (Nat.cast_pos.2 hV)]; exact Real.exp_le_exp.2 h

theorem w570754 {u v a b : ℝ} (hu : u ≤ Real.exp a) (w573381 : Real.exp (-b) ≤ v) : u / v ≤ Real.exp (a + b) := by
  have w961853 : 0 < v := (Real.exp_pos _).trans_le w573381
  calc u / v ≤ Real.exp a / v := div_le_div_of_nonneg_right hu w961853.le
    _ ≤ Real.exp a / Real.exp (-b) := div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) w573381
    _ = Real.exp (a + b) := by rw [← Real.exp_sub, sub_neg_eq_add]

theorem w644516 {u v a b : ℝ} (hu : Real.exp (-a) ≤ u) (w961853 : 0 < v) (w573381 : v ≤ Real.exp b) :
    Real.exp (-(a + b)) ≤ u / v := by
  calc Real.exp (-(a + b)) = Real.exp (-a) / Real.exp b := by rw [neg_add, Real.exp_add, Real.exp_neg b, div_eq_mul_inv]
    _ ≤ Real.exp (-a) / v := div_le_div_of_nonneg_left (Real.exp_pos _).le w961853 w573381
    _ ≤ u / v := div_le_div_of_nonneg_right hu w961853.le

theorem w297139 {a b : ℕ} {x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h1 : Real.log a ≤ x) (h2 : Real.log b ≤ y) :
    Real.log ((a * b : ℕ) : ℝ) ≤ x + y := by
  rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 ha.ne') (Nat.cast_ne_zero.2 hb.ne')]; linarith

theorem w494109 {ι : Type} (s : Finset ι) {f : ι → ℕ} {b : ι → ℝ} (hf : ∀ i, 0 < f i)
    (h : ∀ i, Real.log (f i) ≤ b i) : Real.log ((∏ i ∈ s, f i : ℕ) : ℝ) ≤ ∑ i ∈ s, b i := by
  rw [Nat.cast_prod, Real.log_prod (fun i _ => Nat.cast_ne_zero.2 (hf i).ne')]
  exact Finset.sum_le_sum fun i _ => h i
end Real

end w439130.w966260.Loc.w991617

namespace w439130.w966260.Loc
open Polynomial NumberField IsDedekindDomain w439130.w966260.Core w991617

theorem w275283 : w015720 := by
  intro w623020 hNB w012328 γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k g
  classical
  obtain ⟨w417174, hX⟩ := w623020 γ (σ ⊕ ν) 𝒜.W X k 𝒜.monic.1
  obtain ⟨w121947, hD⟩ := w623020 γ (σ ⊕ ν) 𝒜.W (C 𝒜.D) k 𝒜.monic.1
  obtain ⟨eB, hB⟩ := w623020 γ (σ ⊕ ν) 𝒜.W (𝒜.be g) k 𝒜.monic.1
  choose w679729 hY using fun j => w623020 γ (σ ⊕ ν) 𝒜.W (𝒜.y g j) k 𝒜.monic.1
  choose w316332 hR using fun i => w623020 γ (σ ⊕ ν) (𝒜.w646542 g i) X k (𝒜.monic.2 g i)
  choose eZ w512847 using fun i => w623020 γ (σ ⊕ ν) (𝒜.w646542 g i) (𝒜.w476996 g i) k (𝒜.monic.2 g i)
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = w417174 + w121947 + eB + ∑ j, w679729 j + ∑ i, w316332 i + ∑ i, eZ i := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) := ⟨_, rfl⟩
  refine ⟨e, ?_⟩
  intro J c t L _ _ _ ϑ w167635
  obtain ⟨w513829, hc, ht⟩ := w167635.size
  obtain ⟨w456859, hWs, w344271, w370961⟩ := w167635.field
  obtain ⟨w013541, hD0, hsep⟩ := w167635.w765667
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact w456859
  have w632629 : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, w990911, w477404, w693917⟩ := hX J c t w513829 hc ht
  obtain ⟨w491573, w313790, w726173, w415589⟩ := hD J c t w513829 hc ht
  obtain ⟨w151294, w055903, w548949, w221249⟩ := hB J c t w513829 hc ht
  choose w496742 w511518 w615175 w106164 using fun j => hY j J c t w513829 hc ht
  choose w504208 w885025 w660986 w741127 using fun i => hR i J c t w513829 hc ht
  choose w589833 w439827 w674079 w677867 using fun i => w512847 i J c t w513829 hc ht
  have w718289 : w294026 c (w851393.v749107 t L) 𝒜.D = ((w294026 c t 𝒜.D : ℚ) : L) := w836545 c t 𝒜.D
  have w039650 : ((w294026 c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, w634623 c (w851393.v749107 t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (w417174 * J) := by
    intro y hy
    have h := w693917 L y hy
    rwa [show w634623 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), w634623 c (w851393.v749107 t L) y (𝒜.w646542 g i) = 0 →
      IsIntegral ℤ ((w504208 i : L) * y) ∧ house ((w504208 i : L) * y) ≤ Real.exp (w316332 i * J) := by
    intro i y hy
    have h := w741127 i L y hy
    rwa [show w634623 c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have w951392 : IsIntegral ℤ ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)) ∧
      house ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)) ≤ Real.exp (w121947 * J) := by
    have h := w415589 L ϑ w370961
    rwa [show w634623 c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((w294026 c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (w836545 c t 𝒜.D)] at h
  obtain ⟨w101355, w755951⟩ : ∃ P : L[X], P = 𝒜.W.map (w294026 c (w851393.v749107 t L)) := ⟨_, rfl⟩
  obtain ⟨w508730, w551916⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.w646542 g i).map (w294026 c (w851393.v749107 t L)) := ⟨_, rfl⟩
  have w384754 : w101355.Monic := by rw [w755951]; exact 𝒜.monic.1.map _
  have w109727 : ∀ i, (w508730 i).Monic := fun i => by rw [w551916]; exact (𝒜.monic.2 g i).map _
  have w557369 : w101355.Splits := by rw [w755951]; exact hWs
  have w574829 : ∀ i, (w508730 i).Splits := fun i => by rw [w551916]; exact w344271 g i
  have w547408 : ∀ y, y ∈ w101355.roots ↔ w634623 c (w851393.v749107 t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots w384754.ne_zero, IsRoot.def, w755951, eval_map]; rfl
  have w245028 : ∀ i y, y ∈ (w508730 i).roots ↔ w634623 c (w851393.v749107 t L) y (𝒜.w646542 g i) = 0 := by
    intro i y; rw [mem_roots (w109727 i).ne_zero, IsRoot.def, w551916, eval_map]; rfl
  have w309427 : IsUnit (w294026 c (w851393.v749107 t L) 𝒜.D) := by rw [w718289]; exact isUnit_iff_ne_zero.2 w039650
  have w373469 : w101355.roots.Nodup := by
    refine w537473 w384754.ne_zero fun y hy => ?_
    have hy' : w634623 c (w851393.v749107 t L) y 𝒜.W = 0 := (w547408 y).1 ((mem_roots w384754.ne_zero).2 hy)
    rw [w755951, derivative_map, eval_map]
    exact ((w013541 L (w851393.v749107 t L) y w309427 hy').1).ne_zero
  have w435834 : ∀ i, (w508730 i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [w626982] at h
    rw [w551916]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = w101355.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨w056248, w845739⟩ : ∃ s : ζ → Finset L, s = fun i => (w508730 i).roots.toFinset := ⟨_, rfl⟩
  have w207513 : ∀ y, y ∈ A ↔ w634623 c (w851393.v749107 t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, w547408]
  have w475601 : ∀ i y, y ∈ w056248 i ↔ w634623 c (w851393.v749107 t L) y (𝒜.w646542 g i) = 0 := by
    intro i y; simp only [w845739, Multiset.mem_toFinset, w245028]
  have w301569 : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (w273410 w101355).trans ?_
    rw [w755951]; exact natDegree_map_le.trans w167635.deg.1
  have w889731 : ∀ i, Fintype.card (w056248 i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, w845739]
    refine (w273410 (w508730 i)).trans ?_
    rw [w551916]; exact natDegree_map_le.trans (w167635.deg.2 g i)
  have w739300 : ∀ i (a : A), w634623 c (w851393.v749107 t L) (a : L) (𝒜.w456816 g i) ∈ w056248 i := fun i a =>
    (w475601 i _).2 ((w013541 L (w851393.v749107 t L) a w309427 ((w207513 a).1 a.2)).2 g i)
  obtain ⟨S, w387680, w372011⟩ : ∃ S : (w149447 𝒜 g c t).w565168 (algebraMap ℚ L) A (fun i => w056248 i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, w739300 i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => w669041 c t (𝒜.w456816 g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((w626982 c t 𝒜.W).trans w755951.symm).trans (by subst hA; exact v406706 w384754 w557369 w373469)
    · exact ((w626982 c t (𝒜.w646542 g i)).trans (congrFun w551916 i).symm).trans
        (by subst w845739; exact v406706 (w109727 i) (w574829 i) (w435834 i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have w152520 : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) w632629
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) w152520
  have w771924 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) w632629
  have w837113 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [w771924 a ha]
    nlinarith [Real.exp_pos (a * J)]
  have w513610 : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (w837113 a ha)
  have hYE : ∀ j, w679729 j + w121947 ≤ E := fun j => by
    have h : w679729 j ≤ ∑ j, w679729 j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, w316332 i ≤ E := fun i => by
    have h : w316332 i ≤ ∑ i, w316332 i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have w459613 : ∀ i, eZ i + w121947 ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have w631487 : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((w207513 _).1 p.1.2)
      have h2 := iX p.2 ((w207513 _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have w713276 : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 w990911.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have w094721 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine w174658 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((w114715 _ φ).trans h1.2)
          ((w114715 _ φ).trans h2.2)).trans (w837113 w417174 (by omega)))
      obtain ⟨N, w595136, w238911, w451192, w812059⟩ := hNB L δ _ H hfin hint w713276 w152520 w094721
      exact ⟨N, w595136, w238911, fun _ => ⟨w451192, w812059⟩⟩
  choose w697783 w341416 w289222 w631487 using w631487
  have w751008 : ∀ i (p : w056248 i × w056248 i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((w504208 i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((w504208 i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((w475601 i _).1 p.1.2)
      have h2 := iR i p.2 ((w475601 i _).1 p.2.2)
      have hint : IsIntegral ℤ ((w504208 i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have w713276 : (w504208 i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (w885025 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have w094721 : house ((w504208 i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine w174658 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((w114715 _ φ).trans h1.2)
          ((w114715 _ φ).trans h2.2)).trans (w837113 (w316332 i) (hRE i)))
      obtain ⟨N, w595136, w238911, w451192, w812059⟩ := hNB L δ _ H hfin hint w713276 w152520 w094721
      exact ⟨N, w595136, w238911, fun _ => ⟨w451192, w812059⟩⟩
  choose w105562 w472393 w687726 w751008 using w751008
  obtain ⟨w278384, w418360, w462885, w129935, w422638⟩ := hNB L δ _ H hfin w951392.1
    (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') w039650) w152520 (w951392.2.trans (w513610 w121947 (by omega)))
  have w571457 := w221249 L ϑ w370961
  have w900736 : w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) ≠ 0 := fun h => w167635.ne g (by
    show w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / w294026 c (w851393.v749107 t L) 𝒜.D = 0
    rw [h, zero_div])
  have w031350 : (w491573 : ℝ) ≤ Real.exp (w121947 * J) := w658942 w313790 w726173
  have w467000 : (w151294 : ℝ) ≤ Real.exp (eB * J) := w658942 w055903 w548949
  have w661843 : ∀ φ : L →+* ℂ, ‖φ ((w491573 : L) * ((w151294 : L) * w634623 c (w851393.v749107 t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((w121947 + eB : ℕ) * J) := by
    intro φ
    rw [w995031, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul w031350 ((w114715 _ φ).trans w571457.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨w375998, w601221, w926025, w071104, w526148⟩ := hNB L δ _ H hfin ((isIntegral_natCast w491573 : IsIntegral ℤ (w491573 : L)).mul w571457.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') (mul_ne_zero (Nat.cast_ne_zero.2 w055903.ne') w900736)) w152520
    (w174658 (Real.exp_pos _).le fun φ => (w661843 φ).trans (w513610 _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p) := ⟨_, rfl⟩
  have w864074 : 0 < ∏ j, w496742 j := Finset.prod_pos fun j _ => w511518 j
  have w391192 : 0 < ∏ i, w504208 i := Finset.prod_pos fun i _ => w885025 i
  have w851574 : 0 < ∏ i, w589833 i := Finset.prod_pos fun i _ => w439827 i
  have w191004 : 0 < ∏ p, w697783 p := Finset.prod_pos fun p _ => w341416 p
  have w126517 : ∀ i, 0 < ∏ p, w105562 i p := fun i => Finset.prod_pos fun p _ => w472393 i p
  have w873842 : 0 < ∏ i, ∏ p, w105562 i p := Finset.prod_pos fun i _ => w126517 i
  have p1 : 0 < VX * w491573 := Nat.mul_pos w990911 w313790
  have p2 : 0 < VX * w491573 * w151294 := Nat.mul_pos p1 w055903
  have w042049 : 0 < VX * w491573 * w151294 * (∏ j, w496742 j) := Nat.mul_pos p2 w864074
  have w182631 : 0 < VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) := Nat.mul_pos w042049 w391192
  have w682313 : 0 < VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) := Nat.mul_pos w182631 w851574
  have w087246 : 0 < w278384 * w375998 := Nat.mul_pos w418360 w601221
  have w105579 : 0 < w278384 * w375998 * (∏ p, w697783 p) := Nat.mul_pos w087246 w191004
  have w358612 : 0 < w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p := Nat.mul_pos w105579 w873842
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos w682313 w358612
  have dX : VX ∣ V := ⟨w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p), by rw [hV]; ring⟩
  have w187344 : w151294 * w278384 ∣ V := ⟨VX * w491573 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p), by rw [hV]; ring⟩
  have w735447 : w375998 ∣ V := ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) *
      (w278384 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p), by rw [hV]; ring⟩
  have w492105 : ∀ j, w496742 j * w278384 ∣ V := fun j => by
    obtain ⟨m, hm⟩ : w496742 j ∣ ∏ j, w496742 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * w491573 * w151294 * m * (∏ i, w504208 i) * (∏ i, w589833 i) * (w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w214359 : ∀ i, w504208 i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : w504208 i ∣ ∏ i, w504208 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * m * (∏ i, w589833 i) * (w278384 * w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w517678 : ∀ i, w589833 i * w278384 ∣ V := fun i => by
    obtain ⟨m, hm⟩ : w589833 i ∣ ∏ i, w589833 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * m * (w375998 * (∏ p, w697783 p) * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w958069 : ∀ p, w697783 p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : w697783 p ∣ ∏ p, w697783 p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) * (w278384 * w375998 * m * ∏ i, ∏ p, w105562 i p),
      by rw [hV, hm]; ring⟩
  have w403967 : ∀ i p, w105562 i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, w105562 i p) ∣ ∏ i, ∏ p, w105562 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : w105562 i p ∣ ∏ p, w105562 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * w491573 * w151294 * (∏ j, w496742 j) * (∏ i, w504208 i) * (∏ i, w589833 i) * (w278384 * w375998 * (∏ p, w697783 p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have w347809 : ∑ i, ∑ _p : w056248 i × w056248 i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : w056248 i × w056248 i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (w056248 i) (w889731 i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have w939143 : (E : ℝ) * J = w417174 * J + w121947 * J + eB * J + ∑ j, (w679729 j : ℝ) * J + ∑ i, (w316332 i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have w491809 : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := w297139 w182631 w851574 (w297139 w042049 w391192 (w297139 p2 w864074 (w297139 p1 w055903
      (w297139 w990911 w313790 w477404 w726173) w548949) (w494109 Finset.univ w511518 w615175))
      (w494109 Finset.univ w885025 w660986)) (w494109 Finset.univ w439827 w674079)
    have w079641 := w297139 w105579 w873842 (w297139 w087246 w191004 (w297139 w418360 w601221 w462885 w926025)
      (w494109 Finset.univ w341416 w289222))
      (w494109 Finset.univ w126517 fun i => w494109 Finset.univ (w472393 i) (w687726 i))
    have l := w297139 w682313 w358612 l1 w079641
    rw [← hV] at l
    have hA2 := hsq A w301569
    linarith
  have w039821 : (e : ℝ) * J = E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    rw [he, hH]; push_cast; ring
  have w639332 : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have w137697 : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    rw [w039821]
    have := mul_le_mul_of_nonneg_right w639332 hK0
    linarith [w771924 a ha]
  have w396822 : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + w121947 * J)) ≤ ‖τ ((w294026 c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => w959883 w031350 τ (w422638 τ)
  refine ⟨A, fun i => w056248 i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (w207513 ϑ).2 w370961⟩, V, w387680 _, w301569, w889731, hV0, ?_, ?_, ?_⟩
  · rw [w039821]; linarith [w491809]
  · intro w q hw
    dsimp only [w149447, v992012]
    simp only [w387680, w372011, w868223]
    refine ⟨⟨fun a => ?_, fun a a' w988971 => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact w012328 L w q V _ hw hV0 (w112597 dX (iX a ((w207513 _).1 a.2)).1)
    · exact (w216058 hw (w341416 (a, a')) hV0 (w958069 (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 w990911.ne') (sub_ne_zero.2 fun h => w988971 (Subtype.ext h)))
        (w631487 (a, a') w988971).1).trans (w736268 (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact w012328 L w q V _ hw hV0 (w112597 (w214359 i) (iR i σ' ((w475601 i _).1 σ'.2)).1)
    · exact (w216058 hw (w472393 i (σ', σ'')) hV0 (w403967 i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (w885025 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (w751008 i (σ', σ'') hσ).1).trans
        (w736268 (isIntegral_natCast (w504208 i) : IsIntegral ℤ (w504208 i : L)) _)
    · exact w012328 L w q V _ hw hV0 (w112597 w187344
        (w439304 w313790 w039650 (w221249 L a ((w207513 _).1 a.2)).1 w129935))
    · exact w012328 L w q V _ hw hV0 (w112597 (w492105 j)
        (w439304 w313790 w039650 (w106164 j L a ((w207513 _).1 a.2)).1 w129935))
    · exact w012328 L w q V _ hw hV0 (w112597 (w517678 i)
        (w439304 w313790 w039650 (w677867 i L σ' ((w475601 i _).1 σ'.2)).1 w129935))
    · have h := w216058 hw w601221 hV0 w735447
        (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') (mul_ne_zero (Nat.cast_ne_zero.2 w055903.ne') w900736)) w071104
      have e1 : (w491573 : L) * ((w151294 : L) * w634623 c (w851393.v749107 t L) ϑ (𝒜.be g)) =
          ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L))) *
            (w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / ((w294026 c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff w039650]; ring
      rw [e1] at h
      exact h.trans (w736268 ((isIntegral_natCast w151294 : IsIntegral ℤ (w151294 : L)).mul w951392.1) _)
  · intro τ
    dsimp only [w149447]
    simp only [w387680, w372011, w868223]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (w173068 w990911 (iX a ((w207513 _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (w137697 w417174 (by omega))))
    · rw [map_div₀, norm_div]
      refine (w570754 (w173068 w055903 (w221249 L a ((w207513 _).1 a.2)).2 τ) (w396822 τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := w137697 (eB + w121947) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (w570754 (w173068 (w511518 j) (w106164 j L a ((w207513 _).1 a.2)).2 τ)
        (w396822 τ)).trans (Real.exp_le_exp.2 ?_)
      have := w137697 (w679729 j + w121947) (hYE j); push_cast at this; linarith
    · have w713276 : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (w959883 (w658942 w990911 w477404) τ ((w631487 (a, a') w713276).2 τ))
      have := w137697 w417174 (by omega); linarith
    · exact (w173068 (w885025 i) (iR i σ' ((w475601 i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (w137697 (w316332 i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (w570754 (w173068 (w439827 i) (w677867 i L σ' ((w475601 i _).1 σ'.2)).2 τ)
        (w396822 τ)).trans (Real.exp_le_exp.2 ?_)
      have := w137697 (eZ i + w121947) (w459613 i); push_cast at this; linarith
    · have w713276 : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (w959883 (w658942 (w885025 i) (w660986 i)) τ ((w751008 i (σ', σ'') w713276).2 τ))
      have := w137697 (w316332 i) (hRE i); linarith
    · have hden : (w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 w055903.ne') (mul_ne_zero (Nat.cast_ne_zero.2 w313790.ne') w039650)
      have w961853 : 0 < ‖τ ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have w573381 : ‖τ ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + w121947 : ℕ) * J) := by
        rw [w995031, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul w467000 ((w114715 _ τ).trans w951392.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / ((w294026 c t 𝒜.D : ℚ) : L) =
          (w491573 : L) * ((w151294 : L) * w634623 c (w851393.v749107 t L) ϑ (𝒜.be g)) /
            ((w151294 : L) * ((w491573 : L) * ((w294026 c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff w039650 hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (w634623 c (w851393.v749107 t L) ϑ (𝒜.be g) / ((w294026 c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (w644516 (w526148 τ) w961853 w573381)
      have := w137697 (eB + w121947) (by omega); push_cast at this ⊢; linarith

end w439130.w966260.Loc
