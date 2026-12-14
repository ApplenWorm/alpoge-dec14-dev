import P.M00775
import P.M58801
import P.M19582
import P.M29515
import P.M82888

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w109777 {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

private theorem w509001 {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

private theorem w743196 {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : v174850 (w158898 r (m + 1))) :
    ((weight (fun v : v973332 (w158898 r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * v957260 p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [v957260]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, w763942, mul_add]
  | single v k =>
    have w573381 : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, w846084.w221478, w269440, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at w573381 ⊢
    rw [← Nat.add_sub_cancel' w573381, pow_add]
    field_simp

theorem w712777 : w049882 := by
  intro w557112 hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ w646079 he w562577
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have w527694 : 0 < p ^ m := pow_pos hp0 m
  have w267003 : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast w527694
  set w : v973332 (w158898 r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ v973332 (w158898 r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (v129527 K (w158898 r (m + 1))) :=
    Submodule.span K ((fun I => D p K I Q) '' {I : v174850 (w158898 r (m + 1)) | v957260 p 1 I ≤ c})
  have w239140 : ∀ Q' ∈ U, Q' ∈ w652669 p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (w652669 p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact w846084.w588131 hI Q) hQ'
  have w365926 : ∀ Q' ∈ U, Q' ∈ w271546 p (w158898 r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := w271546 p (w158898 r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : v957260 p 1 a ≤ γ - v957260 p 1 I := w780248 I hQ ha
      show v957260 p 1 a ≤ γ
      linarith [w846084.w166256 (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : w444436 w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((w563870 (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_,
        fun v => ?_, ?_⟩
    · have h1 : v957260 p 1 a ≤ γ := w365926 Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [w743196, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 w267003.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) w527694
    · have w573381 : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel w573381]
    · obtain ⟨R, hR, w221876, hRS⟩ := w562577
      refine ⟨R, ?_, w221876, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hR
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le w646079) w527694
  have w513829 : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ w652669 p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine w846084.w531450 ?_ Q (w911167 (w239140 Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (w509001 w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, w743196, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 w267003]
  obtain ⟨R, w221876, hRS, w806785, w675626⟩ :=
    w557112 (v973332 (w158898 r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m)
        (w652669 p (c + δ) Q) hfd hlt w513829
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have w398848 : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with w954161
  have hT : 0 < T := by
    rw [w954161]
    exact_mod_cast Nat.mul_pos hδ w527694
  have w459112 : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, w954161, hwr, ← w109777, Nat.cast_le]
  have hfin : A.Finite := w459112 ▸ w453686 w398848 T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A :=
      fun β hβ => w459112 ▸ (le_of_lt hβ : weight wr β ≤ T)
  have w725415 := w574760 w398848 hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => w398848 v
  have w046396 : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have w112245 : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [w954161]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at w725415
    exact w725415.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have w137697 : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [w046396]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) w112245 k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, w221876, by rwa [hrange] at hRS,
      w806785, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast w675626 a ha
  rw [w743196, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show v957260 p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ w267003
  calc (p : ℝ) ^ m * v957260 p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) :=
        mul_le_mul_of_nonneg_left w137697 (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (v129527 K (w158898 r n))}

private theorem w630711 {θ : ℝ} {A B : v129527 K (w158898 r n)} (hA : w379328 p q θ A)
    (hB : w379328 p q θ B) :
    w379328 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem w732395 {s t : ℝ} {A B : v129527 K (w158898 r n)} (hA : w379328 p q s A)
    (hB : w379328 p q t B) :
    w379328 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [w079083]
  refine Ideal.sum_mem _ fun x hx => ?_
  have w795580 : v957260 p 1 x.1 + v957260 p 1 x.2 = v957260 p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, w763942]
  by_cases h₁ : v957260 p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem w547751 : w247159 := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ w652669 p c Q, w379328 p q δ A := fun A hA I hI =>
    hq (w846084.w531450 (by linarith) Q (w846084.w850731 hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : w379328 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb =>
          w732395 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => w630711 hx hy
    convert h using 2
    push_cast
    ring

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

variable {σ A : Type} [CommRing A]

private theorem w606209 (w : σ → ℝ) (F G : MvPolynomial σ A) (m n : ℝ)
    (hF : ∀ x ∈ F.support, m ≤ weight w x) (hG : ∀ y ∈ G.support, n ≤ weight w y) (c : σ →₀ ℕ)
    (hc : weight w c = m + n) :
    (F * G).coeff c = (weightedHomogeneousComponent w m F * weightedHomogeneousComponent w n
        G).coeff c := by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun w037897 hxy => ?_
  have hsum : weight w w037897.1 + weight w w037897.2 = m + n := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hxy, hc]
  rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
  by_cases hx : F.coeff w037897.1 = 0
  · simp [hx]
  by_cases hy : G.coeff w037897.2 = 0
  · simp [hy]
  have h1 := hF _ (MvPolynomial.mem_support_iff.mpr hx)
  have h2 := hG _ (MvPolynomial.mem_support_iff.mpr hy)
  simp [show weight w w037897.1 = m by linarith, show weight w w037897.2 = n by linarith]

private theorem w144360 [IsDomain A] (w : σ → ℝ) (F G : MvPolynomial σ A) (a : σ →₀ ℕ)
    (ha : a ∈ F.support) (b : σ →₀ ℕ) (hb : b ∈ G.support) :
    ∃ c ∈ (F * G).support, weight w c ≤ weight w a + weight w b := by
  classical
  obtain ⟨a₀, ha₀, w159613⟩ := F.support.exists_min_image (weight w) ⟨a, ha⟩
  obtain ⟨b₀, hb₀, w366616⟩ := G.support.exists_min_image (weight w) ⟨b, hb⟩
  set F₀ := weightedHomogeneousComponent w (weight w a₀) F
  set G₀ := weightedHomogeneousComponent w (weight w b₀) G
  have hF₀ : F₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff a₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp ha₀ this
  have hG₀ : G₀ ≠ 0 := fun h => by
    have := congrArg (fun P : MvPolynomial σ A => P.coeff b₀) h
    rw [coeff_weightedHomogeneousComponent] at this
    simp at this
    exact MvPolynomial.mem_support_iff.mp hb₀ this
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hF₀ hG₀))
  have hwc : weight w c = weight w a₀ + weight w b₀ :=
    ((weightedHomogeneousComponent_isWeightedHomogeneous _ F).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous _ G)) (MvPolynomial.mem_support_iff.mp hc)
  refine ⟨c, ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, w606209 w F G _ _ w159613 w366616 c hwc]
    exact MvPolynomial.mem_support_iff.mp hc
  · rw [hwc]
    exact add_le_add (w159613 a ha) (w366616 b hb)

private theorem w782150 (w : σ → ℝ) (c : σ →₀ ℕ) : weight (-w) c = -weight w c := by
  simp [weight_apply, Finsupp.sum]

theorem w105064 : w144530 := by
  intro σ A _ _ w F G a ha b hb
  refine ⟨w144360 w F G a ha b hb, ?_⟩
  obtain ⟨c, hc, hle⟩ := w144360 (-w) F G a ha b hb
  refine ⟨c, hc, ?_⟩
  simp only [w782150] at hle
  linarith

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ}

variable (p K) in
private def w764499 (q : Ideal (v129527 K (w158898 r n))) :
    v129527 K (w158898 r n) →+* MvPolynomial (v973332 (w158898 r n)) (v129527 K (w158898 r n) ⧸ q) :=
  (MvPolynomial.map (Ideal.Quotient.mk q)).comp (w073250 p (w158898 r n) K).toRingHom

private theorem w560767 (q : Ideal (v129527 K (w158898 r n))) (F : v129527 K (w158898 r n))
    (I : v174850 (w158898 r n)) :
    I ∈ (w764499 p K q F).support ↔ D p K I F ∉ q := by
  rw [MvPolynomial.mem_support_iff, Ne, ← Ideal.Quotient.eq_zero_iff_mem]
  exact Iff.rfl

variable (p K) in
private def w101881 (q : Ideal (v129527 K (w158898 r n))) (F : v129527 K (w158898 r n)) : Prop :=
  ∃ I ∈ (w764499 p K q F).support, ∃ a ∈ F.support, v957260 p 1 I ≤ v957260 p 1 a / p

theorem w770320 : w451583 := by
  intro ext p _ K _ r n q R θ hq hR w795580 hind
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set w : v973332 (w158898 r n) → ℝ := fun v => (1 : Fin r → ℝ) v.1.1 * w269440 p v
  have hw : ∀ a : v174850 (w158898 r n), v957260 p 1 a = weight w a := fun _ => rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ x : v129527 K (w158898 r n), x ≠ 0 → x ∣ R → w101881 p K q x := by
    intro x
    refine UniqueFactorizationMonoid.induction_on_prime x (fun h => absurd rfl h) ?_ ?_
    · intro x hx _ _
      obtain ⟨c, hc, rfl⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).1 hx
      have w084730 : C c ∉ q := fun h => hq.ne_top (Ideal.eq_top_of_isUnit_mem q h (hc.map C))
      refine ⟨0, (w560767 q _ 0).2 ?_, 0, ?_, by simp [v957260]⟩
      · have hcop : w073250 p (w158898 r n) K (C c) = C (C c) := by
          rw [← algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_apply, algebraMap_eq]
        change (w073250 p (w158898 r n) K (C c)).coeff 0 ∉ q
        rwa [hcop, coeff_zero_C]
      · rw [MvPolynomial.mem_support_iff, coeff_zero_C]
        exact hc.ne_zero
    · intro a f ha hf ih w741467 w157548
      obtain ⟨I₂, hI₂, a₂, ha₂, hle₂⟩ := ih ha ((dvd_mul_left a f).trans w157548)
      obtain ⟨a₁, ha₁, w373821⟩ := hcon f hf.irreducible ((dvd_mul_right f a).trans w157548)
      unfold w379328 at w373821
      push Not at w373821
      obtain ⟨I₁, hle₁, hI₁⟩ := w373821
      rw [← w560767] at hI₁
      obtain ⟨c, hc, hcle⟩ := (ext _ _ w _ _ I₁ hI₁ I₂ hI₂).1
      obtain ⟨c', hc', w748760⟩ := (ext _ _ w _ _ a₁ ha₁ a₂ ha₂).2
      refine ⟨c, by rwa [map_mul], c', hc', ?_⟩
      rw [hw, hw] at hle₁ hle₂ ⊢
      have h : (weight w a₁ + weight w a₂) / (p : ℝ) ≤ weight w c' / p := by gcongr
      rw [add_div] at h
      linarith
  obtain ⟨I, hI, a, ha, hle⟩ := key R hR dvd_rfl
  have hda : v957260 p 1 a ≤ p * θ := ((mem_restrictSupport_iff K).1 w795580) ha
  have hθ : v957260 p 1 I ≤ θ := by
    calc v957260 p 1 I ≤ v957260 p 1 a / p := hle
      _ ≤ p * θ / p := by gcongr
      _ = θ := by field_simp
  exact (w560767 q R I).1 hI (hind I hθ)

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w521263 {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p]
    [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K,
        G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p))
      ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem w336557 : w263877 := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : v973332 (w158898 r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < w158898 r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : v973332 (w158898 r n)) 1) F = 0 := h _ rfl
    rw [← w846084.w197727 l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    w846084.w885402 (w279293 (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := w521263 F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end w439130.w846084

end

end
