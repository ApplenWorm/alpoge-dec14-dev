module
public import P.M76093

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial w439130.V.w618655
open w439130.w966260.v542217 (w007973)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def w296013 (l : ι) : v973332 (fun _ : ι => 2) := ⟨(l, 0), Nat.two_pos⟩

private theorem w223837 (l : ι) : (w296013 l).1 = (l, 0) := rfl

private theorem w579604 {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => 2) K 1 γ ≤ w271546 p _ K 1 γ' := fun _ hQ =>
  (w606670 (p := p)).2 fun a ha => ((w606670 (p := p)).1 hQ a ha).trans h

private theorem w303490 {S : Set (w007973 K 2 ι)} {Q A : w007973 K 2 ι} {b b' c : ℝ}
    (hQ : Q ∈ w271546 p _ K 1 c) (hc : b + c ≤ b') (hA : A ∈ Submodule.span K S * w271546 p _ K 1 b) :
    Q * A ∈ Submodule.span K S * w271546 p _ K 1 b' := by
  refine Submodule.mul_induction_on hA (fun m hm n hn => ?_) fun x y hx hy => ?_
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hm (w579604 (by linarith) (w294710 hQ hn))
  · rw [mul_add]
    exact add_mem hx hy

private theorem w479896 {κ : Type} (ρ : κ → MvPolynomial ι ℤ) {b b' : ℕ} (h : b ≤ b') :
    w298735 p K ρ b ≤ w298735 p K ρ b' :=
  mul_le_mul' le_rfl (w579604 (by exact_mod_cast h))

private theorem w198638 {S : Type} [CommRing S] [Algebra K S]
    (χ : w007973 K 2 ι →ₐ[K] S) (f : MvPolynomial ι ℤ) :
    χ ((w418905 p K f).coeff 0) = aeval (fun l => χ (X (w296013 l))) f := by
  have h := AlgHom.congr_fun (comp_aeval (w317477 p (fun _ : ι => 2) K)
    ((χ.toRingHom.comp (WittVector.constantCoeff (p := p))).toIntAlgHom)) f
  refine h.trans (congrArg (aeval · f) (funext fun l => ?_))
  simp [w317477, w296013]

private theorem w277261 (f f' : MvPolynomial ι ℤ) :
    (w418905 p K (f * f')).coeff 0 =
      (w418905 p K f).coeff 0 * (w418905 p K f').coeff 0 := by
  have h := w198638 (p := p) (AlgHom.id K (w007973 K 2 ι))
  simp only [AlgHom.id_apply] at h
  rw [h, h, h, map_mul]

private theorem w436499 (hComp : w856342) [CharP K p] {κ : Type}
    {ρ : κ → MvPolynomial ι ℤ} {x : w300491 p ι K} (hx : ∀ i, aeval x (ρ i) = 0) {b : ℕ}
    {A : w007973 K 2 ι} (hA : A ∈ w298735 p K ρ b) : ev K _ x A = 0 := by
  rw [w298735] at hA
  refine Submodule.mul_induction_on hA (fun m hm n _ => ?_) fun y z hy hz => by simp [hy, hz]
  rw [map_mul]
  induction hm using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, j, hj, rfl⟩ := hy
    simp [(hComp p K ι (ρ i)).2.2 K x j hj, hx i]
  | zero => simp
  | add y z _ _ hy hz => simp [add_mul, hy, hz]
  | smul a y _ hy => simp [mul_assoc, hy]

private theorem w123801 (hComp : w856342) [CharP K p] (f : MvPolynomial ι ℤ) :
    (w418905 p K f).coeff 0 ∈ w271546 p _ K 1 (f.totalDegree / p) := by
  simpa using ((hComp p K ι f).1 f.totalDegree 1 1 le_rfl zero_le_one fun _ => le_rfl).1

private theorem w747159 (hComp : w856342) [CharP K p] (f : MvPolynomial ι ℤ) :
    w899055 p K f ∈ w271546 p _ K 1 f.totalDegree := by
  have h := w539713 (w123801 hComp (K := K) f) p
  rw [w899055]
  convert h using 1
  field_simp [(Fact.out : p.Prime).ne_zero]

section Local
variable [DecidableEq ι] (𝒟 : v810778 ι) (ξ : v973332 (fun _ : ι => 2) → K)

private def w362524 : MvPolynomial 𝒟.T ℤ →+* K :=
  (aeval fun t : 𝒟.T => ξ (w296013 t.1)).toRingHom

private def w724518 (v : v973332 (fun _ : ι => 2)) : Polynomial K :=
  if h : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then (𝒟.ν ⟨v.1.1, h.1⟩).map (w362524 𝒟 ξ)
  else Polynomial.X - Polynomial.C (ξ v)

private def w083489 : Ideal (w007973 K 2 ι) :=
  Ideal.span (Set.range fun v => Polynomial.aeval (X v) (w724518 𝒟 ξ v))

private def w397478 : w007973 K 2 ι →ₐ[K] w007973 K 2 ι :=
  aeval fun v => if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v)

private theorem w462949 (v : v973332 (fun _ : ι => 2)) :
    w397478 𝒟 ξ (X v) = if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then X v else C (ξ v) :=
  aeval_X _ _

private theorem w684895 (f : w007973 K 2 ι) :
    Ideal.Quotient.mk (w083489 𝒟 ξ) (w397478 𝒟 ξ f) = Ideal.Quotient.mk (w083489 𝒟 ξ) f := by
  have h : (Ideal.Quotient.mkₐ K (w083489 𝒟 ξ)).comp (w397478 𝒟 ξ) =
      Ideal.Quotient.mkₐ K (w083489 𝒟 ξ) := by
    refine algHom_ext fun v => ?_
    by_cases w573381 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · simp [w462949, w573381]
    · simp only [AlgHom.comp_apply, w462949, w573381, ite_false, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.eq.2 ?_).symm
      refine Ideal.subset_span ⟨v, ?_⟩
      simp [w724518, w573381]
  exact AlgHom.congr_fun h f

private theorem w353975 (f : w007973 K 2 ι) : eval ξ (w397478 𝒟 ξ f) = eval ξ f := by
  have h : (aeval ξ).comp (w397478 𝒟 ξ) = aeval ξ := by
    refine algHom_ext fun v => ?_
    by_cases w573381 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 <;> simp [w462949, w573381]
  simpa [coe_aeval_eq_eval] using AlgHom.congr_fun h f

private theorem w575407 (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (l : {l // l ∉ 𝒟.T}) :
    w397478 𝒟 ξ ((w418905 p K (w157710 (fun i : 𝒟.T => X i.1) (X l.1) q)).coeff 0) =
      Polynomial.aeval (X (w296013 l.1)) (q.map (w362524 𝒟 ξ)) := by
  rw [w198638, w157710, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  · refine ringHom_ext (fun n => by simp) fun t => ?_
    simp [w462949, w362524, w223837]
  · simp [w462949, w223837, l.2]

private theorem w964201 (l : {l // l ∉ 𝒟.T}) :
    w724518 𝒟 ξ (w296013 l.1) = (𝒟.ν l).map (w362524 𝒟 ξ) :=
  dite_eq_left ⟨l.2, rfl⟩

private theorem w826452 {v : v973332 (fun _ : ι => 2)} (w573381 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) :
    w724518 𝒟 ξ v = Polynomial.X - Polynomial.C (ξ v) :=
  dite_eq_right w573381

private theorem w866597 [Fintype ι] :
    w397478 𝒟 ξ ((w418905 p K 𝒟.v511422).coeff 0) =
      ∏ v, Polynomial.aeval (X v) (Polynomial.derivative (w724518 𝒟 ξ v)) := by
  have hl (l : {l // l ∉ 𝒟.T}) : w397478 𝒟 ξ ((w418905 p K
      (w157710 (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l)))).coeff 0) =
      Polynomial.aeval (X (w296013 l.1))
        (Polynomial.derivative (w724518 𝒟 ξ (w296013 l.1))) := by
    rw [w575407, w964201, Polynomial.derivative_map]
  have hinj : Set.InjOn (fun l : {l // l ∉ 𝒟.T} => w296013 l.1)
      (Finset.univ : Finset {l // l ∉ 𝒟.T}) :=
    fun l _ l' _ h => Subtype.ext (congrArg (·.1.1) h)
  rw [w198638, v810778.v511422, map_prod]
  rw [Finset.prod_congr rfl fun l _ => (w198638 _ _).symm.trans (hl l)]
  rw [← Finset.prod_image (f := fun v => Polynomial.aeval (X v)
    (Polynomial.derivative (w724518 𝒟 ξ v))) hinj]
  refine Finset.prod_subset (Finset.subset_univ _) fun v _ w573381 => ?_
  have hv' : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0) := by
    rintro ⟨h₁, h₂⟩
    refine w573381 (Finset.mem_image.2 ⟨⟨v.1.1, h₁⟩, Finset.mem_univ _, Subtype.ext ?_⟩)
    exact Prod.ext rfl h₂.symm
  simp [w826452 𝒟 ξ hv']

private def w404168 (y : v973332 (fun _ : ι => 2) → K) (l : ι) : WittVector p K :=
  WittVector.mk p fun n => if h : n < 2 then y ⟨(l, n), h⟩ else 0

private theorem w368710 (hRoot : w927302) [IsAlgClosed K] [CharP K p]
    (hlead : ∀ l, w362524 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0) (y : v973332 (fun _ : ι => 2) → K)
    (hy : ∀ v, (w724518 𝒟 ξ v).eval (y v) = 0 ∧
      (Polynomial.derivative (w724518 𝒟 ξ v)).eval (y v) ≠ 0) :
    ∃ x : w300491 p ι K, w922406 (Set.range 𝒟.rel) x ∧
      ∀ v : v973332 (fun _ : ι => 2), v.1.1 ∈ 𝒟.T ∨ v.1.2 = 0 → (x v.1.1).coeff v.1.2 = y v := by
  have w323894 (v : v973332 (fun _ : ι => 2)) (w573381 : ¬(v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0)) : y v = ξ v := by
    have h := (hy v).1
    rwa [w826452 𝒟 ξ w573381, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_eq_zero] at h
  set φ : MvPolynomial 𝒟.T ℤ →+* WittVector p K :=
    (aeval fun t : 𝒟.T => w404168 y t.1).toRingHom
  have hφ : WittVector.constantCoeff.comp φ = w362524 𝒟 ξ := by
    refine ringHom_ext (fun n => by simp) fun t => ?_
    have h := w323894 (w296013 t.1) fun h => h.1 t.2
    simp only [RingHom.comp_apply, φ, w362524, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X]
    exact h
  have hcoeff (q : Polynomial (MvPolynomial 𝒟.T ℤ)) (a : K) :
      (q.map φ).eval₂ WittVector.constantCoeff a = (q.map (w362524 𝒟 ξ)).eval a := by
    rw [Polynomial.eval₂_map, hφ, Polynomial.eval_map]
  have w432456 (l : {l // l ∉ 𝒟.T}) :
      ∃ Y : WittVector p K, ((𝒟.ν l).map φ).eval Y = 0 ∧ Y.coeff 0 = y (w296013 l.1) := by
    have w573381 := hy (w296013 l.1)
    rw [w964201] at w573381
    have h0 : (φ (𝒟.ν l).leadingCoeff).coeff 0 ≠ 0 := by
      change WittVector.constantCoeff (φ _) ≠ 0
      rw [← RingHom.comp_apply, hφ]
      exact hlead l
    refine hRoot p K _ _ ?_ ?_ ?_
    · rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero φ fun h => h0 (by simp [h])]
    · rw [hcoeff]
      exact w573381.1
    · rw [Polynomial.derivative_map, hcoeff, ← Polynomial.derivative_map]
      exact w573381.2
  choose Y hY w597482 using w432456
  let x : w300491 p ι K := fun l => if h : l ∈ 𝒟.T then w404168 y l else Y ⟨l, h⟩
  refine ⟨x, ?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    have h := hY l
    rw [Polynomial.eval_map] at h
    rw [v810778.rel, w157710, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
    convert h using 2
    · exact ringHom_ext (fun n => by simp) fun t => by simp [x, φ, t.2]
    · simp [x, l.2]
  · rintro ⟨⟨l, j⟩, hj⟩ w573381
    by_cases hl : l ∈ 𝒟.T
    · have hj' : j ≤ 1 := Nat.lt_succ_iff.mp hj
      simp [x, hl, w404168, hj']
    · obtain rfl : j = 0 := w573381.resolve_left hl
      simp only [x, dite_eq_right hl]
      exact w597482 ⟨l, hl⟩

end Local

private theorem w956485 {σ : Type} [DecidableEq σ] (g : σ → MvPolynomial σ K) (w : σ)
    (k : ℕ) (hg : ∀ v, degreeOf w (g v) ≤ if v = w then k else 0) (f : MvPolynomial σ K) :
    degreeOf w (aeval g f) ≤ k * degreeOf w f := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  calc degreeOf w (C (f.coeff m) * ∏ i ∈ m.support, g i ^ m i)
      ≤ ∑ i ∈ m.support, degreeOf w (g i ^ m i) :=
        (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_le _ _ _)
    _ ≤ ∑ i ∈ m.support, m i * (if i = w then k else 0) :=
        Finset.sum_le_sum fun i _ => (degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _ (hg i))
    _ ≤ k * m w := by
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq']
        split_ifs <;> simp [mul_comm]
    _ ≤ k * degreeOf w f := Nat.mul_le_mul_left _ (monomial_le_degreeOf w hm)

private theorem w586498 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : v992012 g P) : v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem w587752 [Fintype ι] [DecidableEq ι] {𝒟 : v810778 ι} {g g' : ℕ} (h : g ≤ g')
    (w438711 : 𝒟.v686540 g) : 𝒟.v686540 g' where
  card_le := w438711.card_le.trans h
  bounded l := ⟨(w438711.bounded l).1.trans h, fun k => w586498 h ((w438711.bounded l).2 k)⟩
  pos := w438711.pos
  w792418 := w586498 h w438711.w792418
  w531426 := w438711.w531426
  w654845 := w438711.w654845

private theorem w169921 {G G' : ℕ → ℕ} (h : Lift G G') (g : ℕ) :
    G (3 * g + G g) + 2 * G g + (3 * g + G g) * G g + 3 * g +
      (2 * g + (3 * g + G g) * g + g * g) ≤ G' g ∧ 1 + (3 * g + G g) + 3 + g ≤ G' g := by
  obtain ⟨⟨hmono, w619423⟩, w571671⟩ := h
  have hsq (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (w619423 b)
  have hle (b : ℕ) : b ≤ G b := by nlinarith [hsq b]
  have hga : 3 * g + 2 ≤ G g := by nlinarith [hsq g]
  have h4 : 3 * g + G g ≤ G (G g) := by nlinarith [hsq (G g)]
  have hc : G (3 * g + G g) ≤ G (G (G g)) := hmono h4
  have hac : G g ≤ G (G (G g)) := (hle _).trans (hmono (hle _))
  have w148024 : (G (G (G g)) + 2) ^ 4 ≤ G (G (G (G g))) :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith [hle (G (G g))])).trans (w619423 _)
  have w832365 : G^[4] g ≤ G^[99] g :=
    Function.monotone_iterate_of_id_le (fun b => hle b) (by norm_num) g
  have hfin : G (G (G (G g))) ≤ G' g := w832365.trans (w571671 g)
  have h₁ : (3 * g + G g) * G g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) hac
  have h₂ : (3 * g + G g) * g ≤ 2 * (G (G (G g)) * G (G (G g))) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) (by omega)
  have h₃ : g * g ≤ G (G (G g)) * G (G (G g)) := Nat.mul_le_mul (by omega) (by omega)
  have h₄ : 8 * G (G (G g)) + 5 * (G (G (G g)) * G (G (G g))) + 4 ≤ (G (G (G g)) + 2) ^ 4 := by
    nlinarith
  constructor <;> omega

private theorem w748790 (hComp : w856342) (hRoot : w927302)
    (w875132 : w850287) (w238149 : w096530) [Fintype ι] [DecidableEq ι] {𝒟 : v810778 ι}
    [IsAlgClosed K] [CharP K p] (hpos : ∀ l, 0 < (𝒟.ν l).natDegree) (w083319 : 𝒟.v511422 ∣ 𝒟.E)
    {A' r c : w007973 K 2 ι}
    {N : Submodule K (w007973 K 2 ι)}
    (w313712 : ∀ l ∉ 𝒟.T, A'.degreeOf ⟨(l, 1), Nat.one_lt_two⟩ = 0)
    (w307406 : ∀ x : w300491 p ι K, w090242 (Set.range 𝒟.rel) 𝒟.E x → ev K _ x A' = 0)
    (w795580 : ∀ l : {l // l ∉ 𝒟.T}, r.degreeOf ⟨(l.1, 0), Nat.two_pos⟩ < (𝒟.ν l).natDegree)
    (hr : c * (w899055 p K 𝒟.E ^ 3 * A') - r ∈
      Submodule.span K (Set.range fun l => (w418905 p K (𝒟.rel l)).coeff 0) * N) :
    (w418905 p K 𝒟.lead).coeff 0 * r = 0 := by
  refine MvPolynomial.funext fun ξ => ?_
  rw [map_mul, map_zero]
  by_cases hξ : eval ξ ((w418905 p K 𝒟.lead).coeff 0) = 0
  · rw [hξ, zero_mul]
  have hlead (l : {l // l ∉ 𝒟.T}) : w362524 𝒟 ξ (𝒟.ν l).leadingCoeff ≠ 0 := by
    have w474137 : aeval (R := K) ξ ((w418905 p K 𝒟.lead).coeff 0) ≠ 0 := hξ
    rw [w198638, v810778.lead, map_prod] at w474137
    have h' := Finset.prod_ne_zero_iff.1 w474137 l (Finset.mem_univ _)
    rw [aeval_rename] at h'
    convert h' using 2
    simp only [w362524, aeval_X]
    rfl
  set I := w083489 𝒟 ξ
  have w713276 (v : v973332 (fun _ : ι => 2)) : w724518 𝒟 ξ v ≠ 0 := by
    by_cases w573381 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
    · obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = w296013 l.1 :=
        ⟨⟨v.1.1, w573381.1⟩, Subtype.ext (Prod.ext rfl w573381.2)⟩
      refine Polynomial.ne_zero_of_natDegree_gt (n := 0) ?_
      rw [w964201, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead _)]
      exact hpos l
    · rw [w826452 𝒟 ξ w573381]
      exact Polynomial.X_sub_C_ne_zero _
  have w836756 (y : v973332 (fun _ : ι => 2) → K)
      (hy : ∀ v, (w724518 𝒟 ξ v).eval (y v) = 0 ∧
        (Polynomial.derivative (w724518 𝒟 ξ v)).eval (y v) ≠ 0) :
      eval y (w899055 p K 𝒟.E * A') = 0 := by
    obtain ⟨x, hx0, hxy⟩ := w368710 𝒟 ξ hRoot hlead y hy
    have hE : eval y (w899055 p K 𝒟.E) = ((aeval x 𝒟.E).coeff 0) ^ p := by
      rw [← (hComp p K ι 𝒟.E).2.2 K x 0 Nat.two_pos, w899055, map_pow]
      congr 1
      have h₁ := w198638 (p := p) (aeval (R := K) y) 𝒟.E
      have h₂ := w198638 (p := p) (ev K (fun _ : ι => 2) x) 𝒟.E
      refine (h₁.trans ?_).trans h₂.symm
      refine congrArg (aeval · 𝒟.E) (funext fun l => ?_)
      simp only [ev, aeval_X]
      exact (hxy _ (Or.inr rfl)).symm
    have hA : eval y A' = ev K _ x A' := by
      change eval₂ (RingHom.id K) y A' = eval₂ (RingHom.id K) (fun v => (x v.1.1).coeff v.1.2) A'
      refine eval₂_congr _ _ _ fun {v m} w573381 hm => (hxy v ?_).symm
      by_contra hcon
      simp only [not_or] at hcon
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : j = 1 := by simp only at hcon hj; omega
      have h₁ := monomial_le_degreeOf ⟨(l, 1), hj⟩ (mem_support_iff.2 hm)
      have h₂ := w313712 l hcon.1
      have h₃ := Finsupp.mem_support_iff.1 w573381
      omega
    rw [map_mul, hE, hA]
    by_cases w076856 : (aeval x 𝒟.E).coeff 0 = 0
    · rw [w076856, zero_pow (Fact.out : p.Prime).ne_zero, zero_mul]
    · rw [w307406 x ⟨hx0, w076856⟩, mul_zero]
  have hSR := w875132 K _ (w724518 𝒟 ξ) (w899055 p K 𝒟.E * A') w713276 w836756
  have w513829 : Ideal.Quotient.mk I ((w418905 p K 𝒟.v511422).coeff 0) ^ 2 *
      Ideal.Quotient.mk I (w899055 p K 𝒟.E * A') = 0 := by
    rw [← w684895, w866597, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact hSR
  obtain ⟨d, hd⟩ := w083319
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le).symm⟩
  have hB : w899055 p K 𝒟.E ^ 3 * A' ∈ I := by
    set a := (w418905 p K 𝒟.v511422).coeff 0
    set b := (w418905 p K d).coeff 0
    have w640775 : w899055 p K 𝒟.E = (a * b) ^ (k + 1) := by
      rw [w899055, hd, w277261, ← hk]
    have h : ((a * b) ^ (k + 1)) ^ 3 * A' =
        a ^ 2 * ((a * b) ^ (k + 1) * A') * (a ^ (2 * k) * b ^ (2 * (k + 1))) := by ring
    rw [← Ideal.Quotient.eq_zero_iff_mem, w640775, h, map_mul, map_mul, map_pow, ← w640775, w513829, zero_mul]
  have hrel (l : {l // l ∉ 𝒟.T}) : (w418905 p K (𝒟.rel l)).coeff 0 ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← w684895, Ideal.Quotient.eq_zero_iff_mem]
    have h := w575407 (p := p) 𝒟 ξ (𝒟.ν l) l
    rw [← w964201] at h
    change w397478 𝒟 ξ ((w418905 p K (w157710 _ _ (𝒟.ν l))).coeff 0) ∈ I
    rw [h]
    exact Ideal.subset_span ⟨_, rfl⟩
  have w477261 : Submodule.span K (Set.range fun l => (w418905 p K (𝒟.rel l)).coeff 0) * N ≤
      I.restrictScalars K := by
    refine Submodule.mul_le.2 fun m hm n _ => I.mul_mem_right n ?_
    refine (Submodule.span_le (p := I.restrictScalars K)).2 ?_ hm
    rintro _ ⟨l, rfl⟩
    exact hrel l
  have w059618 : r ∈ I := by
    have h := I.sub_mem (I.mul_mem_left c hB) (w477261 hr)
    rwa [sub_sub_cancel] at h
  have hfr : w397478 𝒟 ξ r ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, w684895, Ideal.Quotient.eq_zero_iff_mem]
    exact w059618
  have w418967 (v : v973332 (fun _ : ι => 2)) :
      (w397478 𝒟 ξ r).degreeOf v < (w724518 𝒟 ξ v).natDegree := by
    have hle := w956485 (fun u => if u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0 then X u else C (ξ u)) v
      (if v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0 then 1 else 0) ?_ r
    · by_cases w573381 : v.1.1 ∉ 𝒟.T ∧ v.1.2 = 0
      · rw [ite_eq_left w573381, one_mul] at hle
        obtain ⟨l, rfl⟩ : ∃ l : {l // l ∉ 𝒟.T}, v = w296013 l.1 :=
          ⟨⟨v.1.1, w573381.1⟩, Subtype.ext (Prod.ext rfl w573381.2)⟩
        rw [w964201, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (hlead l)]
        exact hle.trans_lt (w795580 l)
      · rw [ite_eq_right w573381, zero_mul] at hle
        rw [w826452 𝒟 ξ w573381, Polynomial.natDegree_X_sub_C]
        exact hle.trans_lt one_pos
    · intro u
      by_cases hu : u.1.1 ∉ 𝒟.T ∧ u.1.2 = 0
      · rw [ite_eq_left hu, degreeOf_X]
        by_cases huv : u = v
        · subst huv
          simp [hu]
        · simp [huv, Ne.symm huv]
      · rw [ite_eq_right hu, degreeOf_C]
        exact Nat.zero_le _
  have w579418 := w238149 K _ (w724518 𝒟 ξ) (w397478 𝒟 ξ r) hfr w418967
  rw [← w353975 𝒟 ξ r, w579418, map_zero, mul_zero]

theorem w682796 : w970710 := by
  intro hComp hRoot w875132 w238149 G G' w922230 w511009 w313416 w884265 ι _ _ 𝒟 g hg
  obtain ⟨hsize, w354342⟩ := w169921 w922230 g
  set g₁ := 3 * g + G g with hg₁
  refine ⟨1 + g₁ + 3 + g, w354342, fun p _ K _ _ _ A hA w307406 => ?_⟩
  have hp := (Fact.out : p.Prime)
  by_cases w076856 : 𝒟.E = 0
  · have h : w899055 p K 𝒟.E = 0 := by simp [w076856, w899055, w418905, hp.ne_zero]
    rw [h, zero_pow (by omega), zero_mul]
    exact zero_mem _
  obtain ⟨-, -, -, w228520⟩ := w511009 ι 𝒟 g hg
  obtain ⟨A', w361005, w146019, hA'⟩ := w313416 ι 𝒟 g hg p K A hA
  have w157548 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      (w418905 p K f).coeff 0 ∈ w271546 p _ K 1 b :=
    w579604 ((div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp.one_lt.le)).trans
      (by exact_mod_cast hf)) (w123801 hComp f)
  have w640775 (f : MvPolynomial ι ℤ) {b : ℕ} (hf : f.totalDegree ≤ b) :
      w899055 p K f ∈ w271546 p _ K 1 b :=
    w579604 (by exact_mod_cast hf) (w747159 hComp f)
  have hE := w640775 𝒟.E hg.w792418.1
  have hB : w899055 p K 𝒟.E ^ 3 * A' ∈ w271546 p _ K 1 g₁ :=
    w579604 (le_of_eq (by push_cast [g₁]; ring)) (w294710 (w539713 hE 3) w361005)
  obtain ⟨r, w547085, hr⟩ := w884265 ι 𝒟 g₁ (w587752 (by omega) hg) p K _ hB
  have w901158 (x : w300491 p ι K) (hx : w090242 (Set.range 𝒟.rel) 𝒟.E x) : ev K _ x A' = 0 := by
    have h := w436499 hComp (fun i => hx.1 _ ⟨i, rfl⟩) hA'
    rwa [map_sub, map_mul, w307406 x hx, mul_zero, zero_sub, neg_eq_zero] at h
  have w036682 := w748790 hComp hRoot w875132 w238149 hg.pos hg.w531426 w146019
    w901158 w547085 hr
  have w262360 := w157548 𝒟.lead w228520.1
  have w836084 := w640775 𝒟.lead w228520.1
  have h₁ : (w418905 p K 𝒟.lead).coeff 0 * (w899055 p K 𝒟.lead ^ g₁ *
      (w899055 p K 𝒟.E ^ 3 * A')) ∈ w298735 p K 𝒟.rel (G g₁ + G g) := by
    have h := w303490 (b' := ((G g₁ + G g : ℕ) : ℝ)) w262360 (by push_cast; rfl) hr
    rw [mul_sub, w036682, sub_zero] at h
    refine mul_le_mul' (Submodule.span_mono ?_) le_rfl h
    rintro _ ⟨l, rfl⟩
    exact ⟨l, 0, Nat.two_pos, rfl⟩
  have hM : (w418905 p K 𝒟.lead).coeff 0 * w899055 p K 𝒟.lead ^ g₁ * w899055 p K 𝒟.E ^ 3 ∈
      w271546 p _ K 1 ((G g + g₁ * G g + 3 * g : ℕ) : ℝ) :=
    w579604 (le_of_eq (by push_cast; ring)) (w294710 (w294710 w262360 (w539713 w836084 g₁)) (w539713 hE 3))
  have h₂ := w303490 (b' := ((G g + (G g + g₁ * G g + 3 * g) : ℕ) : ℝ)) hM
    (by push_cast; rfl) hA'
  have h₃ : (w418905 p K 𝒟.lead).coeff 0 * w899055 p K 𝒟.lead ^ g₁ * w899055 p K 𝒟.E ^ 3 *
      w899055 p K 𝒟.v511422 ^ g * A ∈ w298735 p K 𝒟.rel (G g₁ + 2 * G g + g₁ * G g + 3 * g) := by
    have h := add_mem (w479896 (p := p) (K := K) 𝒟.rel
      (show G g + (G g + g₁ * G g + 3 * g) ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₂)
      (w479896 𝒟.rel (show G g₁ + G g ≤ G g₁ + 2 * G g + g₁ * G g + 3 * g by omega) h₁)
    convert h using 1
    ring
  obtain ⟨c₁, hc₁⟩ := hg.w654845
  obtain ⟨c₂, hc₂⟩ := hg.w531426
  have w795580 (f f' : MvPolynomial ι ℤ) (h : 𝒟.E = f * f') : f'.totalDegree ≤ g := by
    have h' := totalDegree_mul_of_isDomain (left_ne_zero_of_mul (h ▸ w076856))
      (right_ne_zero_of_mul (h ▸ w076856))
    rw [← h] at h'
    have := hg.w792418.1
    omega
  have w462571 : (w418905 p K 𝒟.E).coeff 0 ^ (p - 1) ∈ w271546 p _ K 1 g := by
    refine w579604 ?_ (w539713 (w123801 hComp 𝒟.E) (p - 1))
    have hd : (𝒟.E.totalDegree : ℝ) ≤ g := by exact_mod_cast hg.w792418.1
    calc ((p - 1 : ℕ) : ℝ) * (𝒟.E.totalDegree / p) ≤ p * (𝒟.E.totalDegree / p) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p 1) (by positivity)
      _ ≤ g := by rwa [mul_div_cancel₀ _ (by exact_mod_cast hp.ne_zero)]
  have hQ : (w418905 p K c₁).coeff 0 * (w418905 p K 𝒟.E).coeff 0 ^ (p - 1) *
      w899055 p K c₁ ^ g₁ * w899055 p K c₂ ^ g ∈ w271546 p _ K 1 ((2 * g + g₁ * g + g * g : ℕ) : ℝ) :=
    w579604 (le_of_eq (by push_cast; ring)) (w294710 (w294710 (w294710
      (w157548 c₁ (w795580 _ _ hc₁)) w462571) (w539713 (w640775 c₁ (w795580 _ _ hc₁)) g₁))
      (w539713 (w640775 c₂ (w795580 _ _ hc₂)) g))
  have w371426 : w899055 p K 𝒟.E = (w418905 p K 𝒟.lead).coeff 0 *
      ((w418905 p K c₁).coeff 0 * (w418905 p K 𝒟.E).coeff 0 ^ (p - 1)) := by
    rw [← mul_assoc, ← w277261, ← hc₁, ← pow_succ',
      Nat.sub_add_cancel hp.one_lt.le, w899055]
  have w463963 : w899055 p K 𝒟.E = w899055 p K 𝒟.lead * w899055 p K c₁ := by
    simp only [w899055]
    rw [hc₁, w277261, mul_pow]
  have w530396 : w899055 p K 𝒟.E = w899055 p K 𝒟.v511422 * w899055 p K c₂ := by
    simp only [w899055]
    rw [hc₂, w277261, mul_pow]
  have hsplit : w899055 p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
      ((w418905 p K c₁).coeff 0 * (w418905 p K 𝒟.E).coeff 0 ^ (p - 1) *
        w899055 p K c₁ ^ g₁ * w899055 p K c₂ ^ g) *
      ((w418905 p K 𝒟.lead).coeff 0 * w899055 p K 𝒟.lead ^ g₁ * w899055 p K 𝒟.E ^ 3 *
        w899055 p K 𝒟.v511422 ^ g * A) := by
    calc w899055 p K 𝒟.E ^ (1 + g₁ + 3 + g) * A =
        ((w418905 p K 𝒟.lead).coeff 0 *
          ((w418905 p K c₁).coeff 0 * (w418905 p K 𝒟.E).coeff 0 ^ (p - 1))) *
          (w899055 p K 𝒟.lead * w899055 p K c₁) ^ g₁ * w899055 p K 𝒟.E ^ 3 *
          (w899055 p K 𝒟.v511422 * w899055 p K c₂) ^ g * A := by
          rw [← w371426, ← w463963, ← w530396]
          ring
      _ = _ := by ring
  rw [hsplit]
  exact w479896 𝒟.rel hsize (w303490 hQ (by push_cast; rfl) h₃)

end w439130.w250134.w618655
