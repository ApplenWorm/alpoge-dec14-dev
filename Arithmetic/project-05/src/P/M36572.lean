import P.M00775
import P.M44118

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem v140219 {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have w713276 : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [w713276]
  | add G H hG hH => simp [hG, hH]

private theorem w509001 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem w186963 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : v174850 dep) :
    weight (fun v : v973332 dep => p ^ v.1.2) a = ∑ l, w731930 p a l := by
  simp only [w731930, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem w826270 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : v174850 dep}
    (h : w731930 p b = w731930 p a + w731930 p c) :
    weight (fun v : v973332 dep => p ^ v.1.2) b =
      weight (fun v : v973332 dep => p ^ v.1.2) a + weight (fun v : v973332 dep => p ^ v.1.2) c := by
  rw [w186963, w186963, w186963, h, ← Finset.sum_add_distrib]
  rfl

private theorem w653050 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : v174850 dep} {u : v973332 dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ w731930 p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : v973332 dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [w731930] using h

private theorem w122871 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : v973332 dep) (l : ι) :
    w731930 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [w731930, weight_single]

private theorem w734369 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : v174850 dep} {v : v973332 dep} (ha : a ∈ (D p K I (X v)).support) :
    w731930 p (Finsupp.single v 1) = w731930 p a + w731930 p I := by
  obtain ⟨b, hb, e⟩ := w166669 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def w218811 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (v973332 dep)) :
    v129527 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (v129527 K dep) :=
  ((killCompl (R := v129527 K dep) Subtype.val_injective).restrictScalars K).comp (w073250 p dep K)

private theorem w781040 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (v973332 dep)) (Q : v129527 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (w218811 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  v140219 _ _ _

theorem w417270 : w479054 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨w218811 p K S, ⟨fun v w573381 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, w781040 S⟩
  · have w651042 : v ∈ S := by
      by_contra h
      exact w573381 ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [w781040, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, w379477]
      rfl
    · by_contra w713276
      obtain ⟨a, ha⟩ := ne_zero_iff.1 w713276
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (w734369 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := w653050 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [w122871, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v w651042 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, w781040] at hβ
    rw [← w509001]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (w794605 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (v129527 K (w158898 r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := w826270 p (w734369 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, w797683, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : v973332 (w158898 r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [w781040] at ha
    obtain ⟨b, hb, e⟩ := w166669 ha
    rw [← w509001, ← w826270 p e]
    exact hQ b hb

end w439130.w846084
