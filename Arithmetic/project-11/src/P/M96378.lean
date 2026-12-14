import P.M22050
import P.M09828

section

noncomputable section
namespace w403962.w820376.w057328
open w357961 w357961.w560388.w846893 MvPolynomial
  w820376.w057328.w384654
open w357961.w080701 (w702044)

section w384654
variable {p : ℕ} [Fact p.Prime] {γ Φ : Type} {s : ℕ} (𝓜 : w759676.w972680 γ s Φ Unit)
  (c : γ → WittVector p (w702044 p)) (n : ℕ) (hn : 0 < n)

private theorem w139873 (i : Fin (w384654.w117076 (w384654.w197318 𝓜
    c)).length) :
    Fact (Irreducible (w384654.w381131 (w702044 p) s n (w384654.w197318 𝓜 c) hn i)) :=
  ⟨w384654.w312534 (w702044 p) s n (w384654.w992002 𝓜 c) hn i⟩

private abbrev w427834 (i : Fin (w384654.w117076 (w384654.w197318 𝓜
    c)).length) : Type :=
  AdjoinRoot (w384654.w381131 (w702044 p) s n (w384654.w197318 𝓜 c) hn i)

private def w837017 (i : Fin (w384654.w117076 (w384654.w197318 𝓜 c)).length) :
    w384654.w084030 (w702044 p) s n →ₐ[w702044 p] w427834 𝓜 c n hn i :=
  ((Algebra.ofId (w384654.w856303 (w702044 p) s n) (w427834 𝓜 c n hn i)).restrictScalars (w702044
      p)).comp
    (IsScalarTower.toAlgHom (w702044 p) (w384654.w084030 (w702044 p) s n) (w384654.w856303 (w702044 p) s
        n))

private def w175196 (i : Fin (w384654.w117076 (w384654.w197318 𝓜 c)).length)
    :
    w300491 p (Fin s) (w427834 𝓜 c n hn i) :=
  fun l => WittVector.mk p fun j => if h : j < n then w837017 𝓜 c n hn i (X ⟨(l, j), h⟩) else 0

private theorem w646673 (i : Fin (w384654.w117076 (w384654.w197318 𝓜
    c)).length) :
    ev (w702044 p) (fun _ : Fin s => n) (w175196 𝓜 c n hn i) = w837017 𝓜 c n hn i :=
  MvPolynomial.algHom_ext fun w => by
    simp [ev, w175196, w.2]
    rfl

private theorem w289494 (i : Fin (w384654.w117076 (w384654.w197318 𝓜
    c)).length) :
    Function.Injective (w837017 𝓜 c n hn i) := by
  have := w139873 𝓜 c n hn i
  intro x y h
  apply IsFractionRing.injective (w384654.w084030 (w702044 p) s n) (w384654.w856303 (w702044 p) s
      n)
  exact (algebraMap (w384654.w856303 (w702044 p) s n) (w427834 𝓜 c n hn i)).injective h

private theorem w808554 (i : Fin (w384654.w117076 (w384654.w197318 𝓜
    c)).length) :
    w384654.w679184 (w175196 𝓜 c n hn i) = (w837017 𝓜 c n hn i).comp
        (w384654.v545052 (w702044 p) s n hn) :=
  MvPolynomial.algHom_ext fun l => by
    simp [w384654.w679184, w175196, hn, w384654.v545052,
        w384654.w614688]

private theorem w325023 (i : Fin (w384654.w117076 (w384654.w197318 𝓜
    c)).length) :
    ((w384654.w749530 (w384654.w197318 𝓜 c) i).map
      (w384654.w679184 (w175196 𝓜 c n hn i) :
        MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i)).eval
        (AdjoinRoot.root _) = 0 := by
  have e : (w384654.w679184 (w175196 𝓜 c n hn i) :
      MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i) =
      (AdjoinRoot.of _).comp (w384654.w526226 (w702044 p) s n hn) := by
    rw [w808554]
    exact RingHom.ext fun x => rfl
  rw [e, ← Polynomial.map_map, Polynomial.eval_map]
  exact AdjoinRoot.eval₂_root _

end w384654

theorem w473688 : w657308 := by
  intro γ Φ _ _ s 𝓜 I n g hV hn p _ c hc
  obtain ⟨hM, hC, hB⟩ := hV
  obtain ⟨a, a', _, _, hCe⟩ := hC
  by_cases hd : w384654.w483732 𝓜 c = 0
  · refine ⟨0, fun _ => w702044 p, fun _ => inferInstance, fun _ => inferInstance, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun Ω' _ _ T' w223361 v' h _ => ?_⟩
    exfalso
    have h0 : (w002467 (w384654.w207823 c Ω') T' 𝓜.dl).coeff 0 = 0 := by
      rw [w384654.w029034]
      change w384654.w679184 T' (w384654.w483732 𝓜 c) = 0
      rw [hd, map_zero]
    have h1 := h.1.map WittVector.constantCoeff
    rw [WittVector.constantCoeff_apply] at h1
    exact not_isUnit_zero (h0 ▸ h1)
  set q := w384654.w197318 𝓜 c with w603913
  have hq : q.Monic := w384654.w992002 𝓜 c
  have inst : ∀ i, Fact (Irreducible (w384654.w381131 (w702044 p) s n q hn i)) :=
      w139873 𝓜 c n hn
  have hex : ∀ i, ∃ (Θ : WittVector p (w427834 𝓜 c n hn i))
      (v : w300491 p Φ (w427834 𝓜 c n hn i)), Θ.coeff 0 = AdjoinRoot.root _ ∧
        w281707 𝓜 p c (w175196 𝓜 c n hn i) Θ v := fun i =>
    w384654.w368710 𝓜 hM hc _ _
      (by
        rw [w808554, AlgHom.comp_apply]
        intro h0
        have h1 : w384654.v545052 (w702044 p) s n hn (w384654.w483732 𝓜 c) = 0 :=
          w289494 𝓜 c n hn i (by rw [h0, map_zero])
        exact hd (w384654.w793371 (w702044 p) s n hn (by rw [h1, map_zero])))
      (by
        rw [show (w384654.w197318 𝓜 c).map (w384654.w679184 (w175196 𝓜 c n hn
            i) :
            MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i) =
              (w384654.w749530 q i * w384654.w810337 q i).map (w384654.w679184
                  (w175196 𝓜 c n hn i) :
                MvPolynomial (Fin s) (w702044 p) →+* w427834 𝓜 c n hn i)
                    by rw [w384654.w638160 hq i],
          Polynomial.map_mul, Polynomial.eval_mul, w325023, zero_mul])
  choose Θ v w423507 w167635 using hex
  let G : Option (Fin s) → MvPolynomial Φ (w702044 p) :=
    fun o => o.elim (X a - X a') fun l => X (𝓜.fr 𝓜.root l)
  have hG : ∀ o, (G o).totalDegree ≤ 1 := by
    intro o
    cases o with
    | none => exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
    | some l => simp [G, totalDegree_X]
  have w940473 : ∀ i, w215010 I (w384654.w207823 c (w427834 𝓜 c n hn i)) :=
      fun i =>
    w384654.w807605 (WittVector.map (algebraMap (w702044 p) (w427834 𝓜 c n hn i))) hc
  have w107972 : ∀ i j, aeval (fun f => (v j f).coeff 0)
      (bind₁ G ((optionEquivLeft (w702044 p) (Fin s)).symm (w384654.w810337 q i))) =
        ((w384654.w810337 q i).map (w384654.w679184 (w175196 𝓜 c n hn j) :
          MvPolynomial (Fin s) (w702044 p) →+* _)).eval ((Θ j).coeff 0) := by
    intro i j
    obtain ⟨-, -, hfr, -, -⟩ := hM _ _ _ _ _ (w940473 j) (w167635 j).1 (w167635 j).2.1 (w167635 j).2.2
    have w775492 := (hCe _ _ _ _ _ (w940473 j) (w167635 j).1 (w167635 j).2.1 (w167635 j).2.2).1
    rw [aeval_bind₁]
    have hy : (fun o => aeval (fun f => (v j f).coeff 0) (G o)) =
        fun o => o.elim ((Θ j).coeff 0) fun l => (w175196 𝓜 c n hn j l).coeff 0 := by
      funext o
      cases o with
      | none =>
        have := congrArg WittVector.constantCoeff w775492
        rw [map_sub] at this
        simpa [G] using this
      | some l => simp [G, hfr l]
    rw [hy, w384654.w325627]
    rfl
  refine ⟨(w384654.w117076 q).length, w427834 𝓜 c n hn, fun i => inferInstance,
    fun i => inferInstance, w175196 𝓜 c n hn, Θ, v,
    fun i => bind₁ G ((optionEquivLeft (w702044 p) (Fin s)).symm (w384654.w810337 q i)),
    fun i => ⟨w167635 i, ?_, ?_, fun j => ?_⟩, ?_⟩
  · rw [w646673]; exact w289494 𝓜 c n hn i
  · refine (w384654.w302445 G hG _).trans ?_
    have hsym := w384654.w144276 q g (Polynomial.natDegree_map_le.trans hB.2.2.1.1)
      (fun k => by
        rw [w603913, w384654.w197318, Polynomial.coeff_map]
        exact (w384654.w287628 _ _).trans (hB.2.2.1.2 k).1)
    have hne1 : (optionEquivLeft (w702044 p) (Fin s)).symm (w384654.w749530 q i) ≠ 0 := fun h =>
      (w384654.w657295 hq i).ne_zero
        ((optionEquivLeft (w702044 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    have hne2 : (optionEquivLeft (w702044 p) (Fin s)).symm (w384654.w810337 q i) ≠ 0 := fun h =>
      (Polynomial.monic_prod_of_monic _ _ fun k _ => w384654.w657295 hq k).ne_zero
        ((optionEquivLeft (w702044 p) (Fin s)).symm.injective (h.trans (map_zero _).symm))
    rw [← w384654.w638160 hq i, map_mul, totalDegree_mul_of_isDomain hne1 hne2] at hsym
    omega
  · rw [w107972]
    by_cases hij : i = j
    · subst hij
      simp only [iff_true]
      intro h0
      have hu := ((hM _ _ _ _ _ (w940473 i) (w167635 i).1 (w167635 i).2.1 (w167635 i).2.2).1).map
        WittVector.constantCoeff
      rw [WittVector.constantCoeff_apply, w384654.w771447, ←
          Polynomial.derivative_map,
        ← Polynomial.derivative_map] at hu
      change IsUnit (Polynomial.eval _ (Polynomial.derivative (q.map _))) at hu
      rw [← w384654.w638160 hq i, Polynomial.map_mul, Polynomial.derivative_mul,
          Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_mul, h0, w423507 i, w325023] at hu
      simp at hu
    · simp only [hij, iff_false, not_not]
      rw [w384654.w810337, Polynomial.map_prod, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) ?_
      rw [w423507 j]
      exact w325023 𝓜 c n hn j
  · intro Ω' _ _ T' w223361 v' h hinj
    have w101662 : w215010 I (w384654.w207823 c Ω') :=
      w384654.w807605 (WittVector.map (algebraMap (w702044 p) Ω')) hc
    obtain ⟨w546083, v'', h'', w439976, hv''⟩ := w384654.w836453 𝓜 hM hc hn h
    let μ : w384654.w856303 (w702044 p) s n →ₐ[w702044 p] Ω' := IsFractionRing.liftAlgHom hinj
    have hμ : ∀ x, μ (algebraMap (w384654.w084030 (w702044 p) s n) (w384654.w856303 (w702044 p) s
        n) x) =
        ev (w702044 p) (fun _ : Fin s => n) T' x := fun x => by
      simp [μ]
    have hβ : (ev (w702044 p)
        (fun _ : Fin s => n) T').comp (w384654.v545052 (w702044 p) s n hn) =
            w384654.w679184 T' :=
      MvPolynomial.algHom_ext fun l => by
        rw [AlgHom.comp_apply, w384654.v545052, rename_X, w384654.w679184, aeval_X, ev]
        exact aeval_X _ _
    have w547309 : (q.map (w384654.w679184 T' : MvPolynomial (Fin s) (w702044 p) →+* Ω')).eval
        (w223361.coeff 0) =
        0 := by
      have := congrArg (fun x : WittVector p Ω' => x.coeff 0) h.2.1
      simp only [WittVector.zero_coeff] at this
      rw [← this]
      exact (w384654.w771447 c T' w223361 𝓜.W).symm
    rw [← w384654.w665856 hq, Polynomial.map_prod, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff] at w547309
    obtain ⟨i, -, hi⟩ := w547309
    have hcomp : (μ : w384654.w856303 (w702044 p) s n →+* Ω').comp (w384654.w526226 (w702044 p)
        s n hn) =
        (w384654.w679184 T' : MvPolynomial (Fin s) (w702044 p) →+* Ω') := by
      rw [← hβ]
      exact RingHom.ext fun x => hμ _
    have w432456 : Polynomial.eval₂ (μ : w384654.w856303 (w702044 p) s n →+* Ω') (w223361.coeff 0)
        (w384654.w381131 (w702044 p) s n q hn i) = 0 := by
      rw [w384654.w381131, Polynomial.eval₂_map, hcomp, ← Polynomial.eval_map]
      exact hi
    let χ := AdjoinRoot.liftAlgHom (w384654.w381131 (w702044 p) s n q hn i) μ (w223361.coeff 0) w432456
    have w756915 : ∀ x, χ (w837017 𝓜 c n hn i x) = ev (w702044 p) (fun _ : Fin s => n) T' x := fun x => by
      rw [← hμ]
      exact AdjoinRoot.lift_of w432456
    have w712017 : χ (AdjoinRoot.root _) = w223361.coeff 0 := AdjoinRoot.lift_root w432456
    refine ⟨i, χ, fun f j hj => ?_⟩
    have hP : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') ∘
        w384654.w207823 c (w427834 𝓜 c n hn i) = w384654.w207823 c Ω' := by
      funext g'
      ext k
      simp [WittVector.map_coeff]
    have hT : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') ∘ w175196 𝓜 c n hn i =
        w384654.w608097 n T' := by
      funext l
      ext k
      simp only [Function.comp_apply, WittVector.map_coeff, w175196, w384654.w608097]
      by_cases hk : k < n
      · simp only [hk, dite_true, ite_true, WittVector.coeff_mk]
        rw [RingHom.coe_coe, w756915, ev]
        exact aeval_X _ _
      · simp [hk]
    have w489992 := w384654.w232533 𝓜 (WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω'))
        (w167635 i)
    rw [hP, hT] at w489992
    have : CharP Ω' p := charP_of_injective_ringHom (algebraMap (w702044 p) Ω').injective p
    have w670892 : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') (Θ i) = w546083 := by
      refine w384654.w938952 (𝓜.W.map (w002467 (w384654.w207823 c Ω')
          (w384654.w608097 n T'))) ?_ ?_ ?_ ?_
      · rw [Polynomial.eval_map]; exact h''.2.1
      · rw [Polynomial.eval_map]; exact w489992.2.1
      · rw [WittVector.map_coeff, w423507 i, w439976]
        exact w712017.symm
      · rw [Polynomial.derivative_map, Polynomial.eval_map]
        exact ((hM _ _ _ _ _ w101662 h''.1 h''.2.1 h''.2.2).1).map WittVector.constantCoeff
    have w058217 : WittVector.map (χ : w427834 𝓜 c n hn i →+* Ω') (v i f) = v'' f := by
      apply h''.1.mul_left_cancel
      rw [h''.2.2 f, ← w670892]
      exact w489992.2.2 f
    rw [← hv'' f j hj, ← w058217, WittVector.map_coeff]
    rfl

end w403962.w820376.w057328
