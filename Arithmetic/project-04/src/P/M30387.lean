module
public import P.M39924
public import P.M49128
public import P.M62546
public import P.M80761
public import P.M97077

@[expose] public section

namespace w387988.v622112


open Polynomial UpperHalfPlane Filter
open scoped MatrixGroups

private lemma w063987 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) :
    AnalyticAt ℂ (fun z => R ψ τ₀ (ofComplex z)) τ₁ := by
  have hb : ∀ i, AnalyticAt ℂ (fun z => b i (ofComplex z)) τ₁ := fun i =>
    (UpperHalfPlane.mdifferentiable_iff.1 (hR.expansion i).1).analyticAt
      ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ₁.2)
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.pos.2.ne'
  have heq : (fun z => R ψ τ₀ (ofComplex z)) = fun z =>
      (n : ℂ)⁻¹ * ∑ i, ∑ i', (m ψ i i' : ℂ) * b i τ₀ * b i' (ofComplex z) := by
    funext z
    rw [← hR.tensor ψ τ₀ (ofComplex z) hψ, inv_mul_cancel_left₀ hn]
  rw [heq]
  refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun i' _ => analyticAt_const.mul (hb i'))

private lemma w419961 {S K : Type*} [CommRing S] [CommRing K] (f : S →+* K) (a : K)
    (P : MvPolynomial (Fin 2) S) :
    (MvPolynomial.eval₂ (C.comp f) ![C a, X] P).natDegree ≤ P.degreeOf 1 := by
  rw [MvPolynomial.eval₂_eq']
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [Fin.prod_univ_two]
  simp only [RingHom.coe_comp, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← C_pow, ← mul_assoc, ← C_mul]
  exact (natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.monomial_le_degreeOf 1 hs)

private lemma w391848 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (w820497 : w775361 t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : w081896 ψ τ₀ τ₁) (h0 : w949631 τ₁ ≠ 0) (h1728 : w949631 τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) :
    e ≤ A / p := by
  classical
  set S := Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) with hS
  have hmem : ∀ ψ', ψ' ∈ S ↔ ψ'.det = t := fun ψ' => by simp [hS]
  obtain ⟨Q, hQ, w795580, hconj⟩ := w076961.w501029 hR
  obtain ⟨φ, -, hφ, hfac⟩ := hconj (RingEquiv.refl _)
  have w080488 : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (w012249 p).subtype
      ![w949631 z₁, w949631 z₂]) = ∏ ψ' ∈ S, (X - C (R ψ' z₁ z₂)) := by
    intro z₁ z₂
    simpa [hφ rfl] using hfac z₁ z₂
  have hd : Q.natDegree = S.card := by
    have := congrArg natDegree (w080488 τ₀ τ₀)
    rwa [hQ.natDegree_map, natDegree_finsetProd_X_sub_C_eq_card] at this
  have hcard : 0 < S.card := Finset.card_pos.2 ⟨ψ, (hmem ψ).2 hψ⟩
  set c : ℂ[X] := MvPolynomial.eval₂ (C.comp (w012249 p).subtype) ![C (w949631 τ₀), X]
    (Q.coeff 0) with hc
  have w987073 : ∀ w, c.eval w =
      MvPolynomial.eval₂ (w012249 p).subtype ![w949631 τ₀, w] (Q.coeff 0) := by
    intro w
    rw [hc, ← coe_evalRingHom, MvPolynomial.eval₂_comp_left]
    congr 1
    · ext x
      simp
    · funext i
      fin_cases i <;> simp
  have hfz : ∀ z : ℂ, c.eval (w949631 (ofComplex z)) = ∏ ψ' ∈ S, -R ψ' τ₀ (ofComplex z) := by
    intro z
    rw [w987073, ← MvPolynomial.coe_eval₂Hom, ← coeff_map, w080488, coeff_zero_eq_eval_zero,
      eval_prod]
    simp
  have han : AnalyticAt ℂ (fun z => c.eval (w949631 (ofComplex z))) τ₁ := by
    simp_rw [hfz]
    exact Finset.analyticAt_fun_prod _ fun ψ' h => ((hle ψ' ((hmem ψ').1 h)).1).neg
  have hg : ∀ ψ' ∈ S, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
      ∀ᶠ z in nhds (τ₁ : ℂ), R ψ' τ₀ (ofComplex z) = (z - τ₁) ^ e • g z := fun ψ' h =>
    (natCast_le_analyticOrderAt (hle ψ' ((hmem ψ').1 h)).1).1 (hle ψ' ((hmem ψ').1 h)).2
  choose! g hga w566702 using hg
  have w472461 : ((e * S.card : ℕ) : ℕ∞) ≤
      analyticOrderAt (fun z => (c.map (RingHom.id ℂ)).eval (w949631 (ofComplex z))) τ₁ := by
    rw [Polynomial.map_id]
    refine (natCast_le_analyticOrderAt han).2 ⟨fun z => ∏ ψ' ∈ S, -g ψ' z,
      Finset.analyticAt_fun_prod _ fun ψ' h => (hga ψ' h).neg, ?_⟩
    filter_upwards [(Filter.eventually_all_finset S).2 w566702] with z hz
    rw [hfz, Finset.prod_congr rfl fun ψ' h => by rw [hz ψ' h], smul_eq_mul, pow_mul,
      ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun ψ' _ => ?_
    rw [smul_eq_mul, mul_neg]
  have hdvd := w302526 (RingHom.id ℂ) c τ₁ (w949631 τ₁) rfl h0 h1728 _ w472461
  have hc0 : c ≠ 0 := by
    intro hc0
    have w713276 : ∀ ψ' ∈ S, ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, R ψ' τ₀ (ofComplex z) ≠ 0 := by
      intro ψ' h
      refine ((hle ψ' ((hmem ψ').1 h)).1.eventually_eq_zero_or_eventually_ne_zero).resolve_left
        fun hz => ?_
      exact (w820497 ψ ψ' τ₀ τ₁ hψ ((hmem ψ').1 h) hmo).1 (analyticOrderAt_eq_top.2 hz)
    obtain ⟨z, hz⟩ := ((Filter.eventually_all_finset S).2 w713276).exists
    have h1 := hfz z
    rw [hc0, eval_zero] at h1
    exact Finset.prod_ne_zero_iff.2 (fun ψ' h => neg_ne_zero.2 (hz ψ' h)) h1.symm
  have w389036 : e * S.card ≤ S.card * A / p := by
    have h1 := natDegree_le_of_dvd hdvd hc0
    rw [(monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one] at h1
    have h2 := (w795580 0).2
    rw [hd, Nat.sub_zero] at h2
    exact h1.trans ((w419961 _ _ _).trans h2)
  have hp : 0 < p := (Fact.out : p.Prime).pos
  rw [Nat.le_div_iff_mul_le hp] at w389036 ⊢
  refine Nat.le_of_mul_le_mul_left ?_ hcard
  calc S.card * (e * p) = e * S.card * p := by ring
    _ ≤ S.card * A := w389036

theorem w520395 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (w820497 : w775361 t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (τ₀ τ₁ : ℍ) (hmo : w081896 ψ τ₀ τ₁) (h0 : w949631 τ₁ ≠ 0) (h1728 : w949631 τ₁ ≠ 1728) :
    ∃ (e : ℕ) (H : ℂ → ℂ), AnalyticAt ℂ H τ₁ ∧ H τ₁ ≠ 0 ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁) ∧
      e ≤ A / p := by
  have w019568 := fun ψ' (hψ' : ψ'.det = t) => w820497 ψ ψ' τ₀ τ₁ hψ hψ' hmo
  have w423963 : analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁ =
      ((analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat : ℕ∞) :=
    (ENat.natCast_toNat (w019568 ψ hψ).1).symm
  set e := (analyticOrderAt (fun z => R ψ τ₀ (ofComplex z)) τ₁).toNat with he
  obtain ⟨H, w627908, w918774, w613953⟩ :=
    w327602 (w063987 hR ψ hψ τ₀ τ₁) h0 h1728 e w423963.ge
  have hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁ := fun ψ' hψ' =>
    ⟨w063987 hR ψ' hψ' τ₀ τ₁, w423963 ▸ (w019568 ψ' hψ').2⟩
  exact ⟨e, H, w627908, w613953 w423963, w918774, hle,
    w391848 hR w820497 ψ hψ τ₀ τ₁ hmo h0 h1728 e hle⟩

theorem w807250 {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → w012249 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → w012249 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : w076961 t N A r b β n m R)
    (Q : Polynomial (MvPolynomial (Fin 2) (w012249 p))) (hQ : Q.Monic)
    (hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (w012249 p).subtype
        ![w949631 z₁, w949631 z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)))
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : w949631 τ₁ ≠ 0)
    (h1728 : w949631 τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (w051453 : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (w949631 (ofComplex z) - w949631 τ₁) ^ e * H z)
    (E : Subfield ℂ) (hE : ∀ x ∈ w012249 p, x ∈ E) (x₀ x₁ : E) (hx₀ : (x₀ : ℂ) = w949631 τ₀)
    (hx₁ : (x₁ : ℂ) = w949631 τ₁) (w815617 : H τ₁ ∈ E) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (w376912 (w440014 p E hE) Q x₀).coeff i) ∧
      (w147784 (w376912 (w440014 p E hE) Q x₀) x₁ e).IsRoot ⟨H τ₁, w815617⟩ := by
  classical
  have w369679 : (Q.map (MvPolynomial.map (w440014 p E hE))).Monic := hQ.map _
  have w795580 : (Q.map (MvPolynomial.map (w440014 p E hE))).natDegree = Q.natDegree :=
    hQ.natDegree_map _
  have w099264 : w376912 (RingHom.id E) (Q.map (MvPolynomial.map (w440014 p E hE))) x₀ =
      w376912 (w440014 p E hE) Q x₀ := by
    simp only [w376912, Polynomial.map_map]
    congr 1
    ext <;> simp [w440014]
  have w728137 : ∀ z₁ z₂ : ℍ, (Q.map (MvPolynomial.map (w440014 p E hE))).map
      ((MvPolynomial.eval ![w949631 z₁, w949631 z₂]).comp (MvPolynomial.map E.subtype)) =
      ∏ k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t}, (X - C (R k.1 z₁ z₂)) := by
    intro z₁ z₂
    have hcomp : ((MvPolynomial.eval ![w949631 z₁, w949631 z₂]).comp
        (MvPolynomial.map E.subtype)).comp (MvPolynomial.map (w440014 p E hE)) =
        MvPolynomial.eval₂Hom (w012249 p).subtype ![w949631 z₁, w949631 z₂] := by
      ext <;> simp [w440014]
    rw [Polynomial.map_map, hcomp, hfac, Finset.prod_subtype
      (p := fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t) _ (fun ψ => by simp)]
  obtain ⟨h1, h2⟩ := w673997 _ w369679
    (fun k : {ψ : Matrix (Fin 2) (Fin 2) (ZMod p) // ψ.det = t} => R k.1) w728137 τ₀ τ₁ x₀ x₁ hx₀
    hx₁ h0 h1728 e fun k => hle k.1 k.2
  rw [w099264, w795580] at h1
  rw [w099264] at h2
  exact ⟨h1, h2 ⟨ψ, hψ⟩ H hH w051453 w815617⟩

end w387988.v622112
