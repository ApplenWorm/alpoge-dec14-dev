module
public import P.M93393

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.Core

section Evaluation
variable {γ ι : Type}

private theorem w019039 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (w294026 c x P) = w294026 c (k ∘ x) P := by
  simp only [w294026, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

private theorem w747662 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (w634623 c x Θ a) = w634623 c (k ∘ x) (k Θ) a := by
  simp only [w634623]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => w019039 k c x P

theorem w198108 {S : Type} [CommRing S] (c : γ → ℤ) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (w294026 c (X : ι → MvPolynomial ι ℤ) P) = w294026 c y P := by
  have h := w019039 (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom c X P
  have e : ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom ∘ X) = y := funext fun i => aeval_X y i
  rw [e] at h
  exact h

theorem w107375 (c : γ → ℤ) (o : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv o (w294026 c (X : ι → MvPolynomial ι ℤ) P) = w294026 c X (pderiv (Sum.inr o) P) := by
  classical
  have hX : ∀ v : γ ⊕ ι, pderiv o (w294026 c (X : ι → MvPolynomial ι ℤ) (X v)) = w294026 c X (pderiv (Sum.inr o) (X v)) := by
    intro v
    cases v with
    | inl g => simp [w294026, pderiv_X, Pi.single_apply]
    | inr i =>
      by_cases h : i = o
      · subst h; simp [w294026, pderiv_X]
      · simp [w294026, pderiv_X, Pi.single_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a => simp [w294026, pderiv_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP, hX]

theorem w390352 (c : γ → ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (w294026 c (X : ι → MvPolynomial ι ℤ) P).totalDegree ≤ P.totalDegree := by
  classical
  have hg : ∀ v : γ ⊕ ι, (Sum.elim (fun g => ((c g : ℤ) : MvPolynomial ι ℤ)) X v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl g => rw [Sum.elim_inl, ← eq_intCast C (c g), totalDegree_C]; exact zero_le_one
    | inr i => rw [Sum.elim_inr, totalDegree_X]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [w294026, coe_eval₂Hom, eval₂_monomial,
    show (Int.castRingHom (MvPolynomial ι ℤ)) (P.coeff m) = C (P.coeff m) from
      (eq_intCast _ _).trans (eq_intCast C _).symm]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m v) (hg v))

end Evaluation

section Construction
variable {γ Φ B : Type} {s : ℕ} (𝓜 : v827334 γ s Φ B) (c : γ → ℤ)

abbrev w911957 : MvPolynomial (Fin s) ℤ := w294026 c X 𝓜.dl

abbrev w110237 : Type :=
  AdjoinRoot (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c))).comp (w294026 c X)))

def w822183 (i : Fin s) : w110237 𝓜 c :=
  AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c)) (X i))

def w531198 (f : Φ) : w110237 𝓜 c :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf (w911957 𝓜 c)) * w634623 c (w822183 𝓜 c) (AdjoinRoot.root _) (𝓜.el f)

theorem w238338 (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w294026 c (w822183 𝓜 c) P =
      AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c)) (w294026 c X P)) :=
  (w019039 ((AdjoinRoot.of _).comp (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c)))) c X P).symm

theorem w370256 : w634623 c (w822183 𝓜 c) (AdjoinRoot.root _) 𝓜.W = 0 := by
  have e : w294026 c (w822183 𝓜 c) = (AdjoinRoot.of _).comp
      ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c))).comp (w294026 c X)) :=
    RingHom.ext fun P => w238338 𝓜 c P
  rw [w634623, e, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem w687680 : IsUnit (w294026 c (w822183 𝓜 c) 𝓜.dl) := by
  rw [w238338]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

theorem w644655 (f : Φ) :
    w294026 c (w822183 𝓜 c) 𝓜.dl * w531198 𝓜 c f = w634623 c (w822183 𝓜 c) (AdjoinRoot.root _) (𝓜.el f) := by
  rw [w238338, w531198, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

def w201371 [Fintype Φ] [Fintype B] : ℕ :=
  1 + Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
      (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)

theorem w426788 (hW : 𝓜.W.Monic) (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    w294026 c (w822183 𝓜 c) 𝓜.dl * w531198 𝓜 c x * AdjoinRoot.root _ ^ (a : ℕ) =
      ∑ b : Fin (𝓜.W.natDegree + 1), w294026 c (w822183 𝓜 c) (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)) *
        AdjoinRoot.root _ ^ (b : ℕ) := by
  rw [w644655]
  have hr := Polynomial.modByMonic_add_div (𝓜.el x * Polynomial.X ^ (a : ℕ)) 𝓜.W
  have h1 : w634623 c (w822183 𝓜 c) (AdjoinRoot.root _) (𝓜.el x) * AdjoinRoot.root _ ^ (a : ℕ) =
      w634623 c (w822183 𝓜 c) (AdjoinRoot.root _) ((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W) := by
    have e := congrArg (w634623 c (w822183 𝓜 c) (AdjoinRoot.root _)) hr
    have w547309 : Polynomial.eval₂ (w294026 c (w822183 𝓜 c)) (AdjoinRoot.root _) 𝓜.W = 0 := w370256 𝓜 c
    simp only [w634623, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, w547309, zero_mul,
      add_zero] at e ⊢
    exact e.symm
  rw [h1, w634623, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hW)), ← Fin.sum_univ_eq_sum_range]

theorem w753057 {A : Type} [CommRing A] (w172140 φp a a' b b' w u u' : A) (hph : w172140 * a * u' = -(φp * b * u))
    (ha : a * a' = 1) (hb : b * b' = 1) : w172140 * (b' * w) * u' = -(φp * (a' * w) * u) := by
  linear_combination (a' * b' * w) * hph - (w172140 * b' * w * u') * ha - (φp * a' * w * u) * hb

end Construction

theorem w643806 : w641791 := by
  intro γ Φ B _ _ _ s 𝓜
  classical
  refine ⟨w201371 𝓜, by unfold w201371; omega, fun c hc => ?_⟩
  obtain ⟨-, hinv, w432456, w607761, w424931⟩ := hc (w110237 𝓜 c) (w822183 𝓜 c) (AdjoinRoot.root _) (w531198 𝓜 c)
    (w687680 𝓜 c) (w370256 𝓜 c) (w644655 𝓜 c)
  have hT : (fun i => w531198 𝓜 c (𝓜.fr 𝓜.root i)) = w822183 𝓜 c := funext w432456
  have w133944 : ∀ β, 𝓜.arg (w531198 𝓜 c) β =
      fun o : Option (Fin s) => w531198 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have w700477 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < w201371 𝓜 := by
    unfold w201371; omega
  letI : Algebra ℤ (w110237 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨w110237 𝓜 c, inferInstance,
    { gen := w531198 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      w768924 := 𝓜.w768924
      w947049 := 𝓜.w947049
      step := 𝓜.step
      P := fun β => w294026 c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (w390352 c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := w424931 β hβ
        rw [w133944] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [w198108]; exact h1
        · rw [w107375, w198108]; exact h2
        · rw [w107375, w198108]; exact h3
      jac := fun β => w531198 𝓜 c (𝓜.w353116 β) * ∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr β i))
      w075627 := by
        show w531198 𝓜 c (𝓜.w353116 𝓜.root) * ∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [w607761, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← w432456 i]; exact (hinv _).1
      w270071 := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := w424931 β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), w531198 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), w531198 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show w531198 𝓜 c (𝓜.w353116 β) * (∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr β i))) * w531198 𝓜 c (𝓜.u' β) =
          -(w531198 𝓜 c (𝓜.w353116 (𝓜.par β)) * (∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * w531198 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => w531198 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => w531198 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact w753057 _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := w911957 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      w692732 := by simp
      w657911 := ⟨by rw [hT, w198108]; exact w687680 𝓜 c,
        (w390352 c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => w294026 c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (w390352 c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [w911957, w198108]; exact w426788 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl w547309 => ?_⟩
  · show (w531198 𝓜 c (𝓜.w353116 β) * ∏ i, w531198 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, w531198 𝓜 c (𝓜.fr β i) =
      w531198 𝓜 c (𝓜.w353116 β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (w294026 c X P) = w294026 c T P := fun P =>
      (w019039 (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => w294026 c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (w911957 𝓜 c)) := by
      rw [w911957, hφ]; exact hdl
    obtain ⟨w143137, hφ1⟩ : ∃ w143137 : Localization.Away (w911957 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, w143137 (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (w911957 𝓜 c)) (w911957 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (w911957 𝓜 c) hu P⟩
    have w963865 : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c))).comp
        (w294026 c X))).eval₂ w143137 Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show w143137.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (w911957 𝓜 c))).comp (w294026 c X)) =
          w294026 c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact w547309
    obtain ⟨χ, hχ, w712017⟩ : ∃ χ : w110237 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = w143137 a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift w143137 Θ w963865, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have w609005 : χ ∘ w822183 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, w822183, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (w531198 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [w432456 i]; exact congrFun w609005 i
    · show w294026 c T 𝓜.dl * χ (w531198 𝓜 c f) = w634623 c T Θ (𝓜.el f)
      rw [← w609005, ← w712017, ← w019039, ← w747662, ← map_mul, w644655]

end w439130.w966260.w738162
