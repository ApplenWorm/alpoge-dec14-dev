module
public import P.M79251
public import P.M00524

@[expose] public section

noncomputable section
namespace w387988.w430892.w812110
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : w473788 ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def w408473 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
  ∑ l, h l • pderiv l

theorem w738058 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (y : MvPolynomial (Fin (r + 1)) k) :
    w408473 h y = ∑ l, h l * pderiv l y := by
  rw [w408473, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe, Derivation.smul_apply]

theorem w475676 (D : Derivation k K K) {x : Fin (r + 1) → K}
    {h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} (hh : ∀ l, aeval x (h l) = D (x l))
    (y : MvPolynomial (Fin (r + 1)) k) : aeval x (w408473 h y) = D (aeval x y) := by
  rw [w738058, w671996.v259204, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hh, smul_eq_mul, mul_comm]

theorem v768555 (Φ : ω.w126505 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ i l,
      aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b) := by
  have := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
  choose h hh using this
  exact ⟨h, hh⟩

theorem w480531 (Φ : ω.w126505 o ξ) {b : Fin (r + 1)} (w529691 : ξ b ≠ 0) :
    IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b) = ⊤ := by
  refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨l, rfl⟩
  have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
    rw [Φ.w821796.2.1]
    field_simp
  rw [hl]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)

theorem w974033 {S : Type} [CommRing S] [IsNoetherianRing S] {J p : Ideal S}
    (w062432 : J.IsRadical) (hp : p ∈ J.minimalPrimes) : ∃ c, c ∉ p ∧ ∀ y ∈ p, c * y ∈ J := by
  classical
  haveI : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hc : ∃ c, c ∉ p ∧ ∀ q ∈ J.minimalPrimes, q ≠ p → c ∈ q := by
    by_contra hno
    push_neg at hno
    have hle : (hfin.toFinset.erase p).inf id ≤ p := fun c w672386 => by
      by_contra hcp
      obtain ⟨q, hq, hqp, w173639⟩ := hno c hcp
      exact w173639 ((Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ id q) w672386)
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 hle
    obtain ⟨w076740, hqm⟩ := Finset.mem_erase.1 hq
    have w730487 := hfin.mem_toFinset.1 hqm
    exact w076740 (le_antisymm hqp (hp.2 w730487.1 hqp))
  obtain ⟨c, hcp, w173639⟩ := hc
  refine ⟨c, hcp, fun y hy => ?_⟩
  have e : J = sInf J.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, w062432.radical]
  rw [e, Submodule.mem_sInf]
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _ hy
  · exact Ideal.mul_mem_right _ _ (w173639 q hq hqp)

private theorem w073161 {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {p : Ideal S}
    [p.IsPrime] {c y : S} (hc : c ∉ p) (hy : y ∈ p) (h : δ (c * y) ∈ p) : δ y ∈ p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h3 := sub_mem h (Ideal.mul_mem_right (δ c) _ hy)
  rw [add_sub_cancel_right] at h3
  exact (‹p.IsPrime›.mem_or_mem h3).resolve_left hc

theorem w809194 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {J p : Ideal S} (w513829 : ∀ y ∈ J, δ y ∈ J) (w062432 : J.IsRadical)
    (hp : p ∈ J.minimalPrimes) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨c, hcp, hc⟩ := w974033 w062432 hp
  exact fun y hy => w073161 δ hcp hy (hp.1.2 (w513829 _ (hc y hy)))

theorem w745243 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {P p : Ideal S} {s : S} (hP : ∀ y ∈ P, δ y ∈ P) (w062432 : (P ⊔ Ideal.span {s}).IsRadical)
    (hp : p ∈ (P ⊔ Ideal.span {s}).minimalPrimes) (hs : δ s ∈ p) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  have w271607 : P ⊔ Ideal.span {s} ≤ p := hp.1.2
  obtain ⟨c, hcp, hc⟩ := w974033 w062432 hp
  intro y hy
  obtain ⟨a, ha, t', ht', hat⟩ := Submodule.mem_sup.1 (hc y hy)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have w217862 : s ∈ p := w271607 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  refine w073161 δ hcp hy ?_
  rw [← hat, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (w271607 (Ideal.mem_sup_left (hP a ha)))
    (add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ w217862))

theorem w083411 [CharZero k] (hρ : v178736 ρ) (Φ : ω.w126505 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (w529691 : ξ b ≠ 0) {h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hh : ∀ i l, aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b))
    {s : MvPolynomial (Fin (r + 1)) k} (hs : aeval (fun l => ξ l / ξ b) s ≠ 0)
    (w062432 : (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical)
    (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L) (hx : w309589 k (fun l => ξ l / ξ b) x)
    (hs0 : aeval x s = 0) (w522544 : ∀ i, aeval x (w408473 (h i) s) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  classical
  have hδ : ∀ i y, aeval (fun l => ξ l / ξ b) (w408473 (h i) y) =
      Φ.D i (aeval (fun l => ξ l / ξ b) y) := fun i y => w475676 (Φ.D i) (hh i) y
  have w125721 : ∀ i, ∀ y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K),
      w408473 (h i) y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
    intro i y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).IsPrime := RingHom.ker_isPrime _
  have w417636 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L) :=
    sup_le (fun y hy => RingHom.mem_ker.2 (hx y (RingHom.mem_ker.1 hy)))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hs0))
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le w417636
  haveI : p.IsPrime := hp.1.1
  have w456186 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ p := le_sup_left.trans hp.1.2
  have w217862 : s ∈ p := hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have w416274 : s ∉ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := fun h' => hs (RingHom.mem_ker.1 h')
  have hnot : ¬ ∀ i, w408473 (h i) s ∈ p := by
    intro w264725
    have hst : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
      rw [← w738058]
      exact w745243 (w408473 (h i)) (w125721 i) w062432 hp (w264725 i) y hy
    exact w416274 (w726105.w249423 hρ Φ hb w529691 (fun i l => (hh i l).symm) p w456186 hst w217862)
  have h1 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (w726105.v452367 p))) := by
    by_contra hle
    push_neg at hle
    apply hnot
    intro i
    have e := w883088.w570264 (w726105.v452367 p) x
      (fun q hq => RingHom.mem_ker.1 (hpQ ((w726105.w344584 p q).1 hq))) hle _ (w522544 i)
    exact (w726105.w344584 p _).1 e
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (w726105.v452367 p))) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) := by
    by_contra hle
    push_neg at hle
    exact w416274 (RingHom.mem_ker.2 (w883088.w570264 (fun l => ξ l / ξ b)
      (w726105.v452367 p)
      (fun q hq => (w726105.w344584 p q).2 (w456186 (RingHom.mem_ker.2 hq))) hle s
      ((w726105.w344584 p s).2 w217862)))
  have h3 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) = Φ.n := by
    obtain ⟨t, y', hy'⟩ := w671996.w741882 (C := K) Φ.adjoin
    obtain ⟨b', -⟩ := w671996.w996701 (K := K) hy'
    have w147913 : t = Φ.n := by
      have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
      simpa using this
    rw [w480531 Φ w529691, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin,
      w147913]
  rw [h3] at h2
  obtain ⟨B, hB⟩ := Cardinal.lt_aleph0.1 (h2.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨A, hA⟩ := Cardinal.lt_aleph0.1 (h1.trans (h2.trans Cardinal.natCast_lt_aleph0))
  rw [hB] at h1 h2
  rw [hA] at h1 ⊢
  have w860464 : A < B := by exact_mod_cast h1
  have h2' : B < Φ.n := by exact_mod_cast h2
  exact_mod_cast (show A + 2 ≤ Φ.n by omega)

end w387988.w430892.w812110
