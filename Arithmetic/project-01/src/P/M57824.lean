module
public import P.M12547

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

theorem w605226 : w207085 := by
  intro w706694 hprime w532567 w289654 w775088 hgen _ M hM w376869 K _ A σ Ω w976298 w364032 L _ _ _ j i y w249225 hy
    w537724
  obtain ⟨U, t, u, N, w354342, w557112, w441061⟩ := w364032
  haveI : (w798904 L i Ω M).IsPrime := hprime A.dim M L i Ω w976298
  obtain ⟨w573277, -, hindep⟩ := w289654 K A σ U t u N M hM w354342 w557112
  have w129940 : X (w450659 hM) ∉ w798904 L i Ω M := w532567 A.dim M hM L i Ω w976298
  have w966046 : w545997 M L i Ω (X (w450659 hM)) ≠ 0 := fun h0 =>
    w129940 (by rw [← w939797]; exact RingHom.mem_ker.2 h0)
  have hrep : ∀ c, w917340 M A i Ω (A.w679184 u N M)
      (w545997 M L i Ω (X c) / w545997 M L i Ω (X (w450659 hM))) := fun c =>
    w428102 w706694 w976298 hM w129940
      (w775088 M hM w376869 K A σ Ω U t u N w976298 ⟨w354342, w557112, w441061⟩ L j i y w249225 hy w537724 c)
  have w582044 : ∀ P : MvPolynomial (w935068 A.dim M) L,
      aeval (fun c => w545997 M L i Ω (X c) /
        w545997 M L i Ω (X (w450659 hM))) P ∈
        w508860 hM (w545997 M L i Ω) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simpa using IntermediateField.algebraMap_mem _ a
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p c hp =>
      rw [map_mul, aeval_X]
      exact mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
  have hex : ∀ f : A.v777681, ∃ x ∈ w508860 hM (w545997 M L i Ω),
      w545039 M A i Ω (A.w679184 u N M) f x := by
    intro f
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    obtain ⟨w492572, -, w547309, w632036, w428379⟩ := w177505 (A := A) w706694 w976298 w129940
      isOpen_univ Set.univ_nonempty
    obtain ⟨P, Q, e, h, V, hP, hQ, w755777, hV, w713276, hf, hPQ⟩ :=
      hgen M hM w376869 K A σ Ω U t u N w976298 ⟨w354342, w557112, w441061⟩ f w492572 w547309 w632036
    obtain ⟨m, w, w071842, w575483, hw, w855329, w871645, w834150, w075955⟩ := w785154 i P Q hP hQ
    let ρ := w545997 M L i Ω
    let zc := w450659 (g := A.dim) hM
    let D : (Fin A.dim → ℂ) → ℂ := w058056 i Ω M (X zc ^ e)
    have hD : ∀ z, w058056 i Ω M (X zc) z ≠ 0 → D z ≠ 0 := fun z hz => by
      have : D z = w058056 i Ω M (X zc) z ^ e := by simp [D, w058056]
      rw [this]
      exact pow_ne_zero _ hz
    have w517902 : ∀ (R : MvPolynomial (w935068 A.dim M) L) (V' : Set (Fin A.dim → ℂ)),
        (∀ z ∈ V', w058056 i Ω M (X zc) z ≠ 0) → w988929 M i Ω (ρ R / ρ (X zc) ^ e)
          (fun z => w058056 i Ω M R z / D z) V' :=
      fun R V' hV' => ⟨R, X zc ^ e, by rw [map_pow], fun z hz => ⟨hD z (hV' z hz), rfl⟩⟩
    let w491099 : Fin (m + m) → w652148 M L i Ω :=
      Fin.append (fun j => ρ (w071842 j) / ρ (X zc) ^ e) (fun j => ρ (w575483 j) / ρ (X zc) ^ e)
    have w176903 : ∀ q, w917340 M A i Ω (A.w679184 u N M) (w491099 q) := by
      intro q
      induction q using Fin.addCases with
      | left j =>
        simp only [w491099, Fin.append_left]
        rw [w482991 ρ w966046 (w855329 j)]
        exact w602196 hrep _
      | right j =>
        simp only [w491099, Fin.append_right]
        rw [w482991 ρ w966046 (w871645 j)]
        exact w602196 hrep _
    obtain ⟨n, a, w511031, hrv⟩ := w430378 _ w491099 w176903
    have w883883 : ∀ j, w491099 (Fin.castAdd m j) = ρ (w071842 j) / ρ (X zc) ^ e := fun j =>
      Fin.append_left _ _ j
    have w879846 : ∀ j, w491099 (Fin.natAdd m j) = ρ (w575483 j) / ρ (X zc) ^ e := fun j =>
      Fin.append_right _ _ j
    let w128421 := Module.finBasis K L
    let d := Module.finrank K L
    let w269027 : Fin m → Fin d → A.v777681 := fun j l =>
      ∑ k, algebraMap K A.v777681 (w128421.repr (a (Fin.natAdd m j) k) l) * (f * w511031 k) +
        ∑ k, algebraMap K A.v777681 (w128421.repr (-a (Fin.castAdd m j) k) l) * w511031 k
    let G : ((Fin A.dim → ℂ) → ℂ) → (Fin n → (Fin A.dim → ℂ) → ℂ) → Fin m → Fin d →
        (Fin A.dim → ℂ) → ℂ := fun hf' hh j l z =>
      ∑ k, σ (w128421.repr (a (Fin.natAdd m j) k) l) * (hf' z * hh k z) +
        ∑ k, σ (w128421.repr (-a (Fin.castAdd m j) k) l) * hh k z
    have w090448 : ∀ (V' : Set (Fin A.dim → ℂ)) (hf' : (Fin A.dim → ℂ) → ℂ)
        (hh : Fin n → (Fin A.dim → ℂ) → ℂ), A.w754741 (A.w679184 u N M) f hf' V' →
        (∀ k, A.w754741 (A.w679184 u N M) (w511031 k) (hh k) V') →
        ∀ j l, A.w754741 (A.w679184 u N M) (w269027 j l) (G hf' hh j l) V' := by
      intro V' hf' hh hfv w527667 j l
      exact ((A.w797705 (A.w679184 u N M) _ (fun k => f * w511031 k)
        (fun k z => hf' z * hh k z) fun k => hfv.mul A _ (w527667 k)).add A _
        (A.w797705 (A.w679184 u N M) _ w511031 hh w527667)).congr A _ fun z _ => rfl
    have w788733 : ∀ (hf' : (Fin A.dim → ℂ) → ℂ) (hh : Fin n → (Fin A.dim → ℂ) → ℂ) j z,
        ∑ l, i (w128421 l) * G hf' hh j l z =
          hf' z * (∑ k, i (a (Fin.natAdd m j) k) * hh k z) -
            ∑ k, i (a (Fin.castAdd m j) k) * hh k z := by
      intro hf' hh j z
      simp only [G, mul_add, Finset.sum_add_distrib]
      rw [w451844 w128421 σ i w249225, w451844 w128421 σ i w249225 (fun k => -a (Fin.castAdd m j) k)]
      simp only [map_neg, neg_mul, Finset.sum_neg_distrib, Finset.mul_sum, ← sub_eq_add_neg]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    have w579418 : ∀ j l, w269027 j l = 0 := by
      obtain ⟨w844658, w883687, hV1, hne1, hh, w527667, w270960⟩ := hrv V hV w713276
      let e' : Fin d × Fin m ≃ Fin (d * m) := finProdFinEquiv
      have w745081 : (letI := σ.toAlgebra; LinearIndependent K
          fun q : Fin (d * m) => i (w128421 (e'.symm q).1) * w (e'.symm q).2) := by
        letI : Algebra L ℂ := i.toAlgebra
        letI : Algebra K ℂ := σ.toAlgebra
        haveI : IsScalarTower K L ℂ := IsScalarTower.of_algebraMap_eq fun k => by
          simp only [RingHom.algebraMap_toAlgebra, ← w249225, RingHom.comp_apply]
        have := (linearIndependent_smul w128421.linearIndependent hw).comp e'.symm e'.symm.injective
        convert this using 1
        funext q
        simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]
      have hY : ∀ j, ∀ z ∈ w844658, (∑ k, i (a (Fin.castAdd m j) k) * hh k z) =
          w058056 i Ω M (w071842 j) z / D z ∧
          (∑ k, i (a (Fin.natAdd m j) k) * hh k z) = w058056 i Ω M (w575483 j) z / D z := by
        intro j z hz
        have h1 := w270960 (Fin.castAdd m j)
        have h2 := w270960 (Fin.natAdd m j)
        rw [w883883] at h1
        rw [w879846] at h2
        exact ⟨h1.v258802 (w517902 _ _ fun z hz => w428379 z (w755777 (w883687 hz))) z hz,
          h2.v258802 (w517902 _ _ fun z hz => w428379 z (w755777 (w883687 hz))) z hz⟩
      have w264725 := hindep _ (fun q => i (w128421 (e'.symm q).1) * w (e'.symm q).2)
        (fun q => w269027 (e'.symm q).2 (e'.symm q).1) (fun q => G h hh (e'.symm q).2 (e'.symm q).1)
        w844658 hV1 hne1 w745081 (fun q => w090448 w844658 h hh (hf.mono A _ w883687) w527667 _ _) (fun z hz => by
          obtain ⟨hQz, w827268⟩ := hPQ z (w883687 hz)
          have hDz := hD z (w428379 z (w755777 (w883687 hz)))
          rw [show (∑ q, i (w128421 (e'.symm q).1) * w (e'.symm q).2 *
              G h hh (e'.symm q).2 (e'.symm q).1 z) =
              ∑ p : Fin d × Fin m, i (w128421 p.1) * w p.2 * G h hh p.2 p.1 z from
            e'.symm.sum_comp (fun p : Fin d × Fin m => i (w128421 p.1) * w p.2 * G h hh p.2 p.1 z),
            Fintype.sum_prod_type, Finset.sum_comm]
          have hj : ∀ j, ∑ l, i (w128421 l) * w j * G h hh j l z =
              w j * (h z * (w058056 i Ω M (w575483 j) z / D z) - w058056 i Ω M (w071842 j) z / D z) := by
            intro j
            rw [← ((hY j) z hz).1, ← ((hY j) z hz).2, ← w788733 h hh j z, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          rw [Finset.sum_congr rfl fun j _ => hj j]
          have hPz : eval (fun c => w304546 M Ω z c) P =
              ∑ j, w j * w058056 i Ω M (w071842 j) z := w834150 _
          have w749761 : eval (fun c => w304546 M Ω z c) Q =
              ∑ j, w j * w058056 i Ω M (w575483 j) z := w075955 _
          have key : h z * eval (fun c => w304546 M Ω z c) Q -
              eval (fun c => w304546 M Ω z c) P = 0 := by
            rw [w827268, div_mul_cancel₀ _ hQz, sub_self]
          rw [hPz, w749761] at key
          have : ∑ j, w j * (h z * (w058056 i Ω M (w575483 j) z / D z) -
              w058056 i Ω M (w071842 j) z / D z) =
              (h z * ∑ j, w j * w058056 i Ω M (w575483 j) z -
                ∑ j, w j * w058056 i Ω M (w071842 j) z) / D z := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
            exact Finset.sum_congr rfl fun _ _ => by field_simp
          rw [this, key, zero_div])
      intro j l
      simpa [e'] using w264725 (e' (l, j))
    obtain ⟨z₁, hz₁⟩ := w713276
    have w723079 : ∑ j, w j * w058056 i Ω M (w575483 j) z₁ ≠ 0 := by
      have : eval (fun c => w304546 M Ω z₁ c) Q =
          ∑ j, w j * w058056 i Ω M (w575483 j) z₁ := w075955 _
      rw [← this]
      exact (hPQ z₁ hz₁).1
    obtain ⟨j₀, -, w095346⟩ := Finset.exists_ne_zero_of_sum_ne_zero w723079
    have w664549 : w058056 i Ω M (w575483 j₀) z₁ ≠ 0 := right_ne_zero_of_mul w095346
    have w431276 : w575483 j₀ ∉ w798904 L i Ω M := fun hmem =>
      w664549 ((w619381 i Ω _).1 hmem z₁)
    refine ⟨ρ (w071842 j₀) / ρ (w575483 j₀), ?_, ?_⟩
    · have w462571 : ρ (X zc) ^ e ≠ 0 := pow_ne_zero _ w966046
      rw [← div_div_div_cancel_right₀ w462571, w482991 ρ w966046 (w855329 j₀),
        w482991 ρ w966046 (w871645 j₀)]
      exact div_mem (w582044 _) (w582044 _)
    · intro V₀ w846249 w776291
      obtain ⟨w352017, w180038, w537358, w528125, w254750⟩ :=
        w177505 (A := A) w706694 w976298 w431276 w846249 w776291
      obtain ⟨w926680, w833244, w390048, w328983, w957288⟩ :=
        w177505 (A := A) w706694 w976298 w129940 w537358 w528125
      obtain ⟨w486047, w241814, hV2, hne2, hh, w527667, w270960⟩ := hrv w926680 w390048 w328983
      obtain ⟨hf', w108747, w548275, hV3, w350953, -, hfv⟩ := w573277 f w486047 hV2 hne2
      refine ⟨w108747, w548275.trans (w241814.trans (w833244.trans w180038)), hV3, w350953, hf', hfv, w071842 j₀,
        w575483 j₀, rfl, fun z hz => ⟨w254750 z (w833244 (w241814 (w548275 hz))), ?_⟩⟩
      have w965683 : ∀ z ∈ w108747, w058056 i Ω M (X zc) z ≠ 0 := fun z hz => w957288 z (w241814 (w548275 hz))
      have w859283 : ∀ k, A.w754741 (A.w679184 u N M) (w511031 k) (hh k) w108747 := fun k =>
        (w527667 k).mono A _ w548275
      have hG : ∀ l, G hf' hh j₀ l z = 0 := by
        intro l
        have w573381 := w090448 w108747 hf' hh hfv w859283 j₀ l
        rw [w579418 j₀ l] at w573381
        have w379955 : A.w754741 (A.w679184 u N M) (0 : A.v777681) (fun _ => 0) w108747 := by
          simpa using A.w503452 (A.w679184 u N M) (0 : K) w108747
        exact w573381.v633342 A _ w379955 z hz
      have w022392 := w788733 hf' hh j₀ z
      simp only [hG, mul_zero, Finset.sum_const_zero] at w022392
      have h1 := w270960 (Fin.castAdd m j₀)
      have h2 := w270960 (Fin.natAdd m j₀)
      rw [w883883] at h1
      rw [w879846] at h2
      have e1 := (h1.mono w548275).v258802 (w517902 _ _ w965683) z hz
      have e2 := (h2.mono w548275).v258802 (w517902 _ _ w965683) z hz
      rw [e1, e2] at w022392
      have hDz := hD z (w965683 z hz)
      have hQz := w254750 z (w833244 (w241814 (w548275 hz)))
      rw [eq_div_iff hQz]
      field_simp at w022392
      linear_combination -w022392
  choose φ₀ w692752 hφ using hex
  have w520599 : ∀ f x, w545039 M A i Ω (A.w679184 u N M) f x → φ₀ f = x :=
    fun f x hx => (hφ f).eq w706694 w976298 hx
  have w468521 : ∀ k : K, w545039 M A i Ω (A.w679184 u N M)
      (algebraMap K A.v777681 k) (algebraMap L _ (algebraMap K L k)) :=
    w317185 w249225
  let φ : A.v777681 →+* w508860 hM (w545997 M L i Ω) :=
    { toFun := fun f => ⟨φ₀ f, w692752 f⟩
      map_one' := Subtype.ext (w520599 1 1 (by simpa using w468521 1))
      map_mul' := fun f f' => Subtype.ext (w520599 _ _ ((hφ f).mul (hφ f')))
      map_zero' := Subtype.ext (w520599 0 0 (by simpa using w468521 0))
      map_add' := fun f f' => Subtype.ext (w520599 _ _ ((hφ f).add (hφ f'))) }
  have w103759 : ∀ f, ((φ f : w508860 hM (w545997 M L i Ω)) :
      w652148 M L i Ω) = φ₀ f := fun f => rfl
  refine ⟨w652148 M L i Ω, inferInstance, inferInstance, w545997 M L i Ω, φ,
    w981859 M L i Ω, ?_, ?_, ?_⟩
  · exact RingHom.ext fun k => Subtype.ext (w520599 _ _ (w468521 k))
  · intro n x hx
    haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
    haveI : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    let w128421 := Module.finBasis K L
    rw [Fintype.linearIndependent_iff] at hx
    apply w102766
    intro g hg
    obtain ⟨V, -, hV, w713276, h, hh⟩ := w545039.w181075 n x (fun k => φ₀ (x k))
      (fun k => hφ (x k)) Set.univ isOpen_univ Set.univ_nonempty
    have w579418 : ∑ k, algebraMap L (w652148 M L i Ω) (g k) * φ₀ (x k) = 0 := by
      have := congrArg Subtype.val hg
      rw [AddSubmonoidClass.coe_finset_sum] at this
      exact this
    have w483853 := w592354 w713276 g (fun k => φ₀ (x k)) h (fun k => (hh k).2)
    rw [w579418] at w483853
    have w333658 : w988929 M i Ω (0 : w652148 M L i Ω) (fun _ => 0) V := by
      simpa using w530802 M i Ω (0 : L) V
    have hsum : ∀ z ∈ V, ∑ k, i (g k) * h k z = 0 := w483853.v258802 w333658
    let cc : Fin n → Fin (Module.finrank K L) → K := fun k l => w128421.repr (g k) l
    have hig : ∀ k, i (g k) = ∑ l, σ (cc k l) * i (w128421 l) := by
      intro k
      conv_lhs => rw [← w128421.sum_repr (g k)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Algebra.smul_def, map_mul, ← w249225]
      rfl
    have w745081 : (letI := σ.toAlgebra; LinearIndependent K fun l => i (w128421 l)) := by
      letI := σ.toAlgebra
      let e : L →ₗ[K] ℂ :=
        { toFun := i
          map_add' := map_add i
          map_smul' := fun k ℓ => by
            simp only [Algebra.smul_def, map_mul, RingHom.id_apply, RingHom.algebraMap_toAlgebra,
              ← w249225, RingHom.comp_apply] }
      exact w128421.linearIndependent.map' e (LinearMap.ker_eq_bot.2 i.injective)
    have w264725 := hindep _ (fun l => i (w128421 l))
      (fun l => ∑ k, algebraMap K A.v777681 (cc k l) * x k)
      (fun l z => ∑ k, σ (cc k l) * h k z) V hV w713276 w745081
      (fun l => A.w797705 (A.w679184 u N M) (fun k => cc k l) x h fun k => (hh k).1)
      (fun z hz => by
        rw [← hsum z hz]
        simp only [hig, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
    have hcc : ∀ l k, cc k l = 0 := fun l =>
      hx (fun k => cc k l) (by simpa [Algebra.smul_def] using w264725 l)
    intro k
    exact w128421.ext_elem fun l => by rw [map_zero, Finsupp.zero_apply]; exact hcc l k
  · let S := Subfield.closure
      (Set.range (algebraMap L (w508860 hM (w545997 M L i Ω))) ∪ Set.range φ)
    let S' : Subfield (w652148 M L i Ω) :=
      S.map (w508860 hM (w545997 M L i Ω)).val.toRingHom
    have w683911 : ∀ a : L, algebraMap L (w652148 M L i Ω) a ∈ S' := fun a =>
      Subfield.mem_map.2 ⟨algebraMap L (w508860 hM (w545997 M L i Ω)) a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
    have w388304 : ∀ f, φ₀ f ∈ S' := fun f =>
      Subfield.mem_map.2 ⟨φ f, Subfield.subset_closure (Or.inr ⟨f, rfl⟩), w103759 f⟩
    have w502249 : ∀ c, w545997 M L i Ω (X c) /
        w545997 M L i Ω (X (w450659 hM)) ∈ S' := by
      intro c
      obtain ⟨w492572, -, w547309, w632036, w428379⟩ := w177505 (A := A) w706694 w976298 w129940
        isOpen_univ Set.univ_nonempty
      obtain ⟨n, a, f, w887369⟩ := w775088 M hM w376869 K A σ Ω U t u N w976298
        ⟨w354342, w557112, w441061⟩ L j i y w249225 hy w537724 c
      obtain ⟨h, V, w755777, hV, w713276, hf, hrel⟩ := w887369 w492572 w547309 w632036
      obtain ⟨V', w527709, hV', hne', h', hh'⟩ := w545039.w181075 n f
        (fun k => φ₀ (f k)) (fun k => hφ (f k)) V hV w713276
      have hsum := w592354 hne' a (fun k => φ₀ (f k)) h' (fun k => (hh' k).2)
      have w584661 : w988929 M i Ω
          (w545997 M L i Ω (X c) / w545997 M L i Ω (X (w450659 hM)))
          (fun z => ∑ k, i (a k) * h' k z) V' := by
        refine ⟨X c, X (w450659 hM), rfl, fun z hz => ⟨w428379 z (w755777 (w527709 hz)), ?_⟩⟩
        have e1 : ∀ k, h' k z = h k z := fun k =>
          (hh' k).1.v633342 A _ ((hf k).mono A _ w527709) z hz
        simp only [e1, w914459]
        rw [← hrel z (w527709 hz)]
        rfl
      rw [← hsum.eq w706694 w976298 hV' hne' w584661]
      exact sum_mem fun k _ => mul_mem (w683911 _) (w388304 _)
    let I' := S'.toIntermediateField w683911
    have hle : w508860 hM (w545997 M L i Ω) ≤ I' := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨c, rfl⟩; exact w502249 c)
    refine eq_top_iff.2 fun s _ => ?_
    have hs : (s : w652148 M L i Ω) ∈ S' := hle s.2
    obtain ⟨s', hs', hss'⟩ := hs
    have : s' = s := Subtype.ext hss'
    exact this ▸ hs'


end w439130.w611278
