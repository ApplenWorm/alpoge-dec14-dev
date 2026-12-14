module
public import P.M69152

@[expose] public section

noncomputable section
namespace w439130.w000119

open w357961 Polynomial

namespace w756441

section w738162

variable {R : Type} [CommRing R] {q : ℕ}

theorem w178384 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    {d : Fin 2 →₀ ℕ} (h : G.coeff d ≠ 0) : d 0 + d 1 = q := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hG h

theorem w197442 {d e : Fin 2 →₀ ℕ} (hde : d 0 + d 1 = e 0 + e 1) (h1 : d 1 = e 1) : d = e := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; omega
  · simpa using h1

theorem w362762 (G : MvPolynomial (Fin 2) R) :
    w193011 G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * X ^ d 1 := by
  simp [w193011, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
    Polynomial.algebraMap_eq]

theorem w594338 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (d : Fin 2 →₀ ℕ) (hd : d 0 + d 1 = q) : (w193011 G).coeff (d 1) = G.coeff d := by
  rw [w362762, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b hb w700477
    by_cases h1 : d 1 = b 1
    · exact absurd (w197442 (by rw [w178384 hG
        (MvPolynomial.mem_support_iff.1 hb), hd]) h1.symm) w700477
    · simp [h1]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem w137608 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) {j : ℕ}
    (hj : q < j) : (w193011 G).coeff j = 0 := by
  rw [w362762, finsetSum_coeff]
  refine Finset.sum_eq_zero fun b hb => ?_
  have := w178384 hG (MvPolynomial.mem_support_iff.1 hb)
  have w713276 : j ≠ b 1 := by omega
  simp [coeff_C_mul, coeff_X_pow, w713276]

theorem w951833 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q) :
    (w193011 G).coeff q = w009707 G 0 1 := by
  have h := w594338 hG (Finsupp.single 1 q) (by simp)
  simp only [Finsupp.single_eq_same] at h
  rw [h, w009707, MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 q)]
  · simp [Fin.prod_univ_two]
  · intro b hb w700477
    have hsum := w178384 hG (MvPolynomial.mem_support_iff.1 hb)
    have h0 : b 0 ≠ 0 := fun h0 => w700477 (w197442 (by simp; omega) (by simp; omega))
    simp [Fin.prod_univ_two, zero_pow h0]
  · intro hd'
    simp [MvPolynomial.notMem_support_iff.1 hd']

theorem w030160 {G H : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (hH : H.IsHomogeneous q) (h : w193011 G = w193011 H) : G = H := by
  ext d
  by_cases hd : d 0 + d 1 = q
  · rw [← w594338 hG d hd, ← w594338 hH d hd, h]
  · have w736210 : G.coeff d = 0 := by
      by_contra h'; exact hd (w178384 hG h')
    have w152520 : H.coeff d = 0 := by
      by_contra h'; exact hd (w178384 hH h')
    rw [w736210, w152520]

theorem w483104 {G : MvPolynomial (Fin 2) R} (hG : G.IsHomogeneous q)
    (h : w009707 G 0 1 ≠ 0) : (w193011 G).natDegree = q := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rwa [w951833 hG])
  exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => w137608 hG hN

theorem w285013 (c : R) (θ : Fin q → R) :
    (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R).IsHomogeneous q := by
  have hp := MvPolynomial.IsHomogeneous.prod Finset.univ
    (fun v => (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0 : MvPolynomial (Fin 2) R))
    (fun _ => 1) fun v _ => (MvPolynomial.isHomogeneous_X R 1).sub
      (MvPolynomial.isHomogeneous_C_mul_X (θ v) 0)
  simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c).mul hp

theorem w538857 (c : R) (θ : Fin q → R) :
    w193011 (MvPolynomial.C c * ∏ v, (MvPolynomial.X 1 - MvPolynomial.C (θ v) * MvPolynomial.X 0) :
      MvPolynomial (Fin 2) R) = Polynomial.C c * ∏ v, (X - Polynomial.C (θ v)) := by
  simp [w193011, map_prod, Polynomial.algebraMap_eq]

end w738162

section Witt

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]

theorem w386931 (z : WittVector p k) :
    z ∈ Ideal.span {(p : WittVector p k)} ↔ z.coeff 0 = 0 := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [mul_comm, ← WittVector.verschiebung_frobenius, WittVector.verschiebung_coeff_zero]
  · intro h
    by_cases hz : z = 0
    · rw [hz]; exact dvd_zero _
    obtain ⟨m, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
    cases m with
    | zero => simp at h; exact absurd h hb
    | succ m => exact (dvd_pow_self _ (Nat.succ_ne_zero m)).mul_right _

theorem w223989 (f : (WittVector p k)[X]) (hf : IsUnit f.leadingCoeff) (a : k)
    (ha : (f.map WittVector.constantCoeff).eval a = 0)
    (hd : (f.map WittVector.constantCoeff).derivative.eval a ≠ 0) :
    ∃ ρ : WittVector p k, f.eval ρ = 0 ∧ ρ.coeff 0 = a := by
  have := WittVector.isAdicCompleteIdealSpanP (p := p) (k := k)
  have := IsAdicComplete.henselianRing (WittVector p k) (Ideal.span {(p : WittVector p k)})
  have hφ : ∀ x : WittVector p k, WittVector.constantCoeff x = x.coeff 0 := fun _ => rfl
  have c0 : ∀ (g : (WittVector p k)[X]) (x : WittVector p k),
      (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
    intro g x
    rw [← hφ, ← hφ, eval_map, eval₂_hom]
  obtain ⟨u, hu⟩ := hf
  have w295639 : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; exact u.inv_mul)
  have hgm : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).map WittVector.constantCoeff =
      Polynomial.C (WittVector.constantCoeff (↑u⁻¹ : WittVector p k)) * f.map WittVector.constantCoeff := by
    rw [Polynomial.map_mul, Polynomial.map_C]
  have hcu : WittVector.constantCoeff (↑u⁻¹ : WittVector p k) ≠ 0 :=
    (u⁻¹.isUnit.map WittVector.constantCoeff).ne_zero
  obtain ⟨ρ, hρ, w538380⟩ := HenselianRing.is_henselian _ w295639 (WittVector.teichmuller p a) (by
      rw [w386931, c0, WittVector.teichmuller_coeff_zero, hgm, eval_mul, eval_C, ha, mul_zero])
    (by
      refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero (p := p) (k := k) _ ?_)
      rw [c0, WittVector.teichmuller_coeff_zero, ← derivative_map, hgm, derivative_C_mul, eval_mul,
        eval_C]
      exact mul_ne_zero hcu hd)
  refine ⟨ρ, ?_, ?_⟩
  · have e : (Polynomial.C (↑u⁻¹ : WittVector p k) * f).eval ρ = 0 := hρ
    rw [eval_mul, eval_C] at e
    exact (u⁻¹.isUnit.mul_right_eq_zero).1 e
  · have e := (w386931 p _).1 w538380
    have hs : (ρ - WittVector.teichmuller p a).coeff 0 = ρ.coeff 0 - a := by
      rw [← hφ, map_sub, hφ, hφ, WittVector.teichmuller_coeff_zero]
    rw [hs, sub_eq_zero] at e
    exact e

end Witt

end w756441

open w756441

theorem w080047 : w756441 := by
  intro p _ q G _ hG hg w965044 u w hΔ hrel
  classical
  set f := w193011 G with w388461
  set φ : WittVector p (w080701.w702044 p) →+* w080701.w702044 p := WittVector.constantCoeff
  have hg0 : w009707 G 0 1 ≠ 0 := hg.ne_zero
  have w795580 : f.natDegree = q := w483104 hG hg0
  have hlead : f.leadingCoeff = w009707 G 0 1 := by
    rw [leadingCoeff, w795580, w388461, w951833 hG]
  have w029106 : f ≠ 0 := fun h => hg0 (by rw [← hlead, h, leadingCoeff_zero])
  set fb := f.map φ with hfb
  have hφg : φ (w009707 G 0 1) ≠ 0 := (hg.map φ).ne_zero
  have w593707 : fb.natDegree = q := by
    rw [hfb, natDegree_map_of_leadingCoeff_ne_zero _ (by rwa [hlead]), w795580]
  have hc : φ w965044 ≠ 0 := (hΔ.map φ).ne_zero
  have w640775 : u.map φ * fb + w.map φ * fb.derivative = Polynomial.C (φ w965044) := by
    rw [hfb, derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hrel,
      Polynomial.map_C]
  have hsep : fb.Separable := by
    refine ⟨Polynomial.C (φ w965044)⁻¹ * u.map φ, Polynomial.C (φ w965044)⁻¹ * w.map φ, ?_⟩
    calc Polynomial.C (φ w965044)⁻¹ * u.map φ * fb + Polynomial.C (φ w965044)⁻¹ * w.map φ * fb.derivative
        = Polynomial.C (φ w965044)⁻¹ * (u.map φ * fb + w.map φ * fb.derivative) := by ring
      _ = 1 := by rw [w640775, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]
  have hcard : fb.roots.card = q := by
    have := IsAlgClosed.card_aroots_eq_natDegree (A := w080701.w702044 p) (B := w080701.w702044 p) (p := fb)
    simpa [aroots, w593707] using this
  set s := fb.roots.toFinset
  have hs : Fintype.card s = q := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots hsep), hcard]
  set e := Fintype.equivFinOfCardEq hs
  set a : Fin q → w080701.w702044 p := fun v => (e.symm v : w080701.w702044 p)
  have ha : Function.Injective a := fun v v' h => e.symm.injective (Subtype.ext h)
  have w303726 : fb ≠ 0 := fun h => by simp [h] at w593707; omega
  have w432456 : ∀ v, fb.eval (a v) = 0 := fun v =>
    ((mem_roots w303726).1 (Multiset.mem_toFinset.1 (e.symm v).2))
  have w197245 : ∀ v, fb.derivative.eval (a v) ≠ 0 := by
    intro v h
    have := congrArg (eval (a v)) w640775
    simp only [eval_add, eval_mul, w432456 v, h, mul_zero, add_zero, eval_C] at this
    exact hc this.symm
  have hL : ∀ v, ∃ ρ : WittVector p (w080701.w702044 p), f.eval ρ = 0 ∧ ρ.coeff 0 = a v := fun v =>
    w223989 p f (by rw [hlead]; exact hg) (a v) (w432456 v) (w197245 v)
  choose θ w262054 w047094 using hL
  have w965683 : (fun v => (θ v).coeff 0) = a := funext w047094
  have w456504 : Function.Injective θ := fun v v' h => ha (by rw [← w047094, ← w047094, h])
  refine ⟨θ, by rw [w965683]; exact ha, ?_⟩
  have hnd : (Finset.univ.val.map θ).Nodup := Multiset.Nodup.map w456504 Finset.univ.nodup
  have hle : Finset.univ.val.map θ ≤ f.roots := (Multiset.le_iff_subset hnd).2 fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.1 hx
    exact (mem_roots w029106).2 (w262054 v)
  have w867651 : (Finset.univ.val.map θ).card = q := by simp
  have hroots : Finset.univ.val.map θ = f.roots :=
    Multiset.eq_of_le_of_card_le hle (by rw [w867651, ← w795580]; exact card_roots' f)
  have hfac : f = Polynomial.C (w009707 G 0 1) * ∏ v, (X - Polynomial.C (θ v)) := by
    have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f) (by rw [← hroots, w867651, w795580])
    rw [← hroots, Multiset.map_map, hlead] at this
    rw [Finset.prod_eq_multiset_prod]
    exact this.symm
  refine w030160 hG (w285013 _ θ) ?_
  rw [w538857, ← w388461]
  exact hfac

end w439130.w000119
