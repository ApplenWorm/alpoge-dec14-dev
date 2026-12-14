import P.M20782
import P.M78241
set_option autoImplicit false

noncomputable section
open MvPolynomial IsLocalRing Matrix

namespace w675311.w682172
variable {N n d a b e : ℕ} {A k E : Type} [CommRing A] [Field k] [Field E] {I I' : Ideal (v288669 N A)} {γ : w915440 N n a A} {g : Matrix (Fin N) (Fin N) A}

theorem val {B C : Type} [CommRing B] [CommRing C] {f : A →+* B} (j : B →+* C) {x : Fin N → B} {w : Fin (n + 1) → Fin N → B} {c : B}
    (h : Val e γ f x w c) : Val e γ (j.comp f) (fun i => j (x i)) (fun i l => j (w i l)) (j c) := fun l S => by
  rw [← hom_eval₂, h l S, map_mul, map_mul, map_pow, map_prod]
  exact congrArg _ (Finset.prod_congr rfl fun t _ => j.map_det _)

theorem on {ψ : A →+* k} (j : k →+* E) {z : Fin N → k} (h : w662836 I (j.comp ψ) fun i => j (z i)) : w662836 I ψ z :=
  ⟨fun u => h.1 (funext fun i => by rw [u]; exact map_zero j), fun f m => (map_eq_zero j).1 ((hom_eval₂ _ _ _ _).trans (h.2 f m))⟩

theorem v075571 {ψ : A →+* k} (j : k →+* E) {z t : Fin N → k} (h : t ∈ v466447 I ψ z) : (fun i => j (t i)) ∈ v466447 I (j.comp ψ) fun i => j (z i) := fun f m => by
  have := congrArg j (h f m)
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, hom_eval₂]).trans this

section
variable [Algebra k E] [PerfectField k] (w582664 : w519771) (w107538 : w723644) (dom : v899157) {ρ : A →+* k} (hρ : Function.Surjective ρ)
  (can : w487496 n a b e I γ) (mod : w887255 n d a b I') {ψ : A →+* E} (hψ : (algebraMap k E).comp ρ = ψ) {x : Fin N → E}
  (o : w662836 I ψ x) (o' : w662836 I' ψ (g.map ψ *ᵥ x)) (w842588 : ∀ t ∈ v466447 I ψ x, g.map ψ *ᵥ t = 0 → t = 0)
  (hP : ∀ f, eval₂ ψ x f = 0 → ∃ h, eval₂ ψ x h ≠ 0 ∧ h * f ∈ I ⊔ (RingHom.ker ρ).map C)
include w582664 w107538 dom hρ can mod hψ o o' w842588 hP

theorem w902116 (w504903 : IntermediateField.adjoin k (Set.range x) = ⊤) : ρ g.det ≠ 0 := by
  obtain ⟨u, c, li, sp, -⟩ := can.2 E ψ x o.1 o.2
  have ev : ∀ (z : Fin N → E) q, aeval z (MvPolynomial.map ρ q) = eval₂ ψ z q := fun z q => by rw [aeval_def, eval₂_map, hψ]
  have ex : ∀ i, ∃ D : Derivation k E E, ∀ l, D (x l) = u i l := fun i => w107538 N k E x (u i) w504903 fun f hf => by
    obtain ⟨f, rfl⟩ := map_surjective ρ hρ f
    rw [ev] at hf
    obtain ⟨h, h0, m⟩ := hP f hf
    obtain ⟨p, w584435, q, w693447, s⟩ := Submodule.mem_sup.1 m
    have q0 : MvPolynomial.map ρ q = 0 := (MvPolynomial.ker_map ρ).ge w693447
    have s' : MvPolynomial.map ρ p = MvPolynomial.map ρ h * MvPolynomial.map ρ f := by rw [← map_mul, ← s, map_add, q0, add_zero]
    have t : ∀ j, eval₂ ψ x (pderiv j p) = eval₂ ψ x h * aeval x (pderiv j (MvPolynomial.map ρ f)) := fun j => by
      rw [← ev, ← pderiv_map, s', pderiv_mul, map_add, map_mul, map_mul, ev x f, hf, mul_zero, zero_add, ev]
    have z : ∑ j, eval₂ ψ x (pderiv j p) * u i j = 0 := sp.subset (Submodule.subset_span ⟨i, rfl⟩) p w584435
    simp only [t, mul_assoc, ← Finset.mul_sum] at z
    exact (mul_eq_zero.1 z).resolve_left h0
  choose D hD using ex
  obtain ⟨P, pp, hP', lin⟩ := mod.integral k ρ
  obtain rfl : P = v609327 (I'.map (MvPolynomial.map ρ)) := Ideal.ext hP'
  obtain ⟨e', γ', w947256⟩ := mod.canonical
  have S := w582664 N k (I'.map (MvPolynomial.map ρ))
  have S' := (w582664 N A I').2.2.2.2.2.2 k ρ
  have c2 := (S.2.2.2.2.2.1 n a b e' _).2 (S'.2.2.1 n a b e' γ' w947256)
  have w538570 := (S.2.2.2.1 E (algebraMap k E) _).1.2 ((S'.2.1 E (algebraMap k E) (g.map ψ *ᵥ x)).1.2 (by rw [hψ]; exact o'))
  have hψ' : ∀ r, ψ r = algebraMap k E (ρ r) := fun r => by rw [← hψ]; rfl
  have w157196 : (fun i j => D i ((g.map ψ *ᵥ x) j)) = (g.map ψ).mulVecLin ∘ u := funext fun i => funext fun j => by
    show D i (∑ l, ψ (g j l) * x l) = ∑ l, ψ (g j l) * u i l
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hψ', ← Algebra.smul_def, ← Algebra.smul_def, Derivation.map_smul, hD]
  intro z
  rw [RingHom.map_det] at z
  obtain ⟨v, v0, w573381⟩ := exists_vecMul_eq_zero_iff.2 z
  have m := dom N n k E _ (g.map ψ *ᵥ x) D pp (fun K _ φ y h => (c2.2 K φ y h.1 h.2).imp fun w ⟨_, h⟩ => ⟨h.1, h.2.1⟩) w538570.2
    (w157196 ▸ li.map (Submodule.disjoint_def.2 fun t m z => w842588 t (sp.subset m) z)) (∑ i, C (v i) * X i) (by
      have : (algebraMap k E ∘ v) ᵥ* g.map ψ = 0 := funext fun j => by
        have := (algebraMap k E).map_vecMul (ρ.mapMatrix g) v j
        rw [w573381, Pi.zero_apply, map_zero] at this
        rw [← hψ]
        exact this.symm
      simp only [map_sum, map_mul, aeval_C, aeval_X]
      exact (dotProduct_mulVec (algebraMap k E ∘ v) _ x).trans (by rw [this, zero_dotProduct]))
  have w702372 := lin _ m (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _)
  exact v0 (funext fun i => by simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single i 1)) w702372)

theorem v657442 : ρ g.det ≠ 0 := by
  obtain ⟨F, _, _, j, z, hj, rfl, w504903⟩ := top (k := k) x
  obtain rfl : j.comp ((algebraMap k F).comp ρ) = ψ := by rw [← hψ, ← hj, RingHom.comp_assoc]
  refine w902116 w582664 w107538 dom hρ can mod rfl (on j o) (on j (by rw [v481252]; exact o')) (fun t m u => ?_) (fun f u => ?_) w504903
  · have := w842588 _ (v075571 j m) (by
      rw [← v481252, u]
      exact funext fun _ => map_zero _)
    exact funext fun i => (map_eq_zero j).1 (congrFun this i)
  · obtain ⟨h, h0, m⟩ := hP f (by rw [← hom_eval₂, u, map_zero])
    exact ⟨h, fun w => h0 (by rw [← hom_eval₂, w, map_zero]), m⟩

end

theorem v044035 (w582664 : w519771) (vb : w968928) (w107538 : w723644) (dom : v899157) (w344057 : w257517) {e' : ℕ} {L F : Type} [Field L] [Field F]
    {O : ValuationSubring L} [PerfectField (ResidueField O)] {V : ValuationSubring F} {I I' P : Ideal (v288669 N O)} {γ γ' : w915440 N n a O}
    {g : Matrix (Fin N) (Fin N) O} {c₀ : O} (can : w487496 n a b e I γ) (w947256 : w487496 n a b e' I' γ')
    (rel : w371575 e e' I I' γ γ' O.subtype (g.map O.subtype) c₀) (π : v288669 N O →+* V) (w837908 : ∀ q ∈ I, π q = 0) (fl : ∀ u, π (C u) = 0 → u = 0)
    (w553975 : ∀ q, IsUnit (π q) ↔ q ∉ P) (w717005 : (maximalIdeal O).map C ≤ P) {i₀ : Fin N} (w794754 : ∑ i, C (g i₀ i) * X i ∉ P)
    (red : ∀ f ∈ P, ∃ h ∉ P, h * f ∈ I ⊔ (maximalIdeal O).map C) : IsUnit c₀ ∧ (0 < a → w887255 n d a b I' → IsUnit g.det) := by
  obtain ⟨f, hf⟩ : ∃ f : O →+* V, f = π.comp C := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Fin N → V, x = fun i => π (X i) := ⟨_, rfl⟩
  have ev : ∀ q, eval₂ f x q = π q := fun q => by rw [hf, hx]; exact (map_mvPolynomial_eq_eval₂ π q).symm
  have w464974 : ∀ u, f u = π (C u) := fun u => by rw [hf]; rfl
  have loc : IsLocalHom f := ⟨fun r u => by_contra fun w => (w553975 _).1 (w464974 r ▸ u) (w717005 (Ideal.mem_map_of_mem _ w))⟩
  have w379032 : Function.Injective (V.subtype.comp f) :=
    V.subtype_injective.comp ((injective_iff_map_eq_zero f).2 fun u z => fl u (w464974 u ▸ z))
  obtain ⟨φ, hφ⟩ : ∃ φ : L →+* F, φ.comp O.subtype = V.subtype.comp f :=
    ⟨IsFractionRing.lift w379032, RingHom.ext fun r => IsFractionRing.lift_algebraMap w379032 r⟩
  have uy : IsUnit ((g.map f *ᵥ x) i₀) := by
    have := (w553975 _).2 w794754
    rw [← ev, eval₂_sum] at this
    simp only [eval₂_mul, eval₂_C, eval₂_X] at this
    exact this
  have w093729 : ∃ i, IsUnit (x i) := (exists_of_isUnit_sum (s := Finset.univ) (f := fun i => f (g i₀ i) * x i) uy).imp fun i h => isUnit_of_mul_isUnit_right h.2
  have w944199 : ∀ q ∈ I, eval₂ f x q = 0 := fun q m => (ev q).trans (w837908 q m)
  have w487464 : ∀ {K : Type} [Field K] (j : V →+* K) {J : Ideal (v288669 N O)} {z : Fin N → V}, (∃ i, IsUnit (z i)) → (∀ q ∈ J, eval₂ f z q = 0) →
      w662836 J (j.comp f) fun i => j (z i) := fun j J z ⟨i, u⟩ h =>
    ⟨fun w => (u.map j).ne_zero (congrFun w i), fun q m => by rw [← hom_eval₂, h q m, map_zero]⟩
  obtain ⟨w, c, v1, f1, f2, -⟩ := w344057 N n a b e O F V f I γ x can w093729 w944199
  have R := rel F φ (fun i => V.subtype (x i)) fun i j => V.subtype (w i j)
  have w656176 : (g.map O.subtype).map φ = g.map (V.subtype.comp f) := by
    rw [← hφ]
    rfl
  rw [hφ, w656176] at R
  simp only [← v481252 f V.subtype g] at R
  obtain ⟨r1, r2, w080042⟩ := R (w487464 V.subtype w093729 w944199) f1
  have w280421 : ∀ q ∈ I', eval₂ f (g.map f *ᵥ x) q = 0 := fun q m =>
    V.subtype_injective ((hom_eval₂ q f V.subtype _).trans ((r1.2 q m).trans (map_zero V.subtype).symm))
  obtain ⟨w', c', v2, w207706, w816711, la⟩ := w344057 N n a b e' O F V f I' γ' _ w947256 ⟨i₀, uy⟩ w280421
  choose M hM using fun i => la (g.map f *ᵥ w i) (r2.2.subset (Submodule.subset_span ⟨i, rfl⟩))
  have hj : ∀ {K : Type} [Field K] (j : V →+* K) i, (fun l => j ((g.map f *ᵥ w i) l)) = ∑ s, (j.mapMatrix (Matrix.of M)) i s • fun l => j (w' s l) :=
    fun j i => funext fun l => by
      rw [hM, Finset.sum_apply, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ => map_mul j _ _
  have B := vb N n a e' O F γ' (V.subtype.comp f) (fun i => V.subtype ((g.map f *ᵥ x) i)) fun i l => V.subtype (w' i l)
  have v3 := w080042 _ (val V.subtype v1)
  rw [(funext (hj V.subtype) : (fun i l => V.subtype ((g.map f *ᵥ w i) l)) = _)] at v3
  have q := B.2.1 r1.1 w207706.1 _ _ ((B.1 _ _).1 v3) (val V.subtype v2)
  rw [show φ c₀ = V.subtype (f c₀) from RingHom.congr_fun hφ c₀, ← RingHom.map_det, ← map_pow, ← map_mul, ← map_mul] at q
  have un : IsUnit (f c₀ * c * (Matrix.of M).det ^ a) := V.subtype_injective q ▸ c'.isUnit
  refine ⟨(isUnit_map_iff f _).1 (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left un)), fun a0 mod => ?_⟩
  have w069117 := ((isUnit_pow_iff a0.ne').1 (isUnit_of_mul_isUnit_right un)).map (residue V)
  rw [RingHom.map_det] at w069117
  letI := (ResidueField.map f).toAlgebra
  have w830936 : ∀ q, eval₂ ((residue V).comp f) (fun i => residue V (x i)) q ≠ 0 ↔ q ∉ P := fun q => by
    rw [← hom_eval₂, ev, residue_ne_zero_iff_isUnit, w553975]
  refine (residue_ne_zero_iff_isUnit _).1 (v657442 w582664 w107538 dom residue_surjective can mod (ResidueField.map_comp_residue f) (w487464 (residue V) w093729 w944199)
    (by rw [← v481252 f (residue V) g x]; exact w487464 (residue V) ⟨i₀, uy⟩ w280421) (fun t m => inj w816711.1 w069117.ne_zero (fun i => ?_) t (f2.2.superset m)) fun p z => ?_)
  · exact (v481252 f (residue V) g (w i)).symm.trans (hj (residue V) i)
  · obtain ⟨h, h0, m⟩ := red p (by_contra fun w => (w830936 p).2 w z)
    exact ⟨h, (w830936 h).2 h0, by rw [ker_residue]; exact m⟩

end w675311.w682172

namespace w675311

theorem w271872 : w696729 → w968928 → w723644 → v899157 → w257517 → w119564 := by
  intro K vb w107538 dom w344057 N n d a b e e' L _ O _ I I' γ γ' g c₀ can w947256 w091073 ⟨i₀, j₀, un⟩ rel
  obtain ⟨Q, P, w132485, w462872, w620991, w989620, fl, w717005, w794754, red⟩ := w091073 (g i₀) ⟨j₀, un⟩
  obtain ⟨V, π, w837908, w553975⟩ := w682172.v485645 w989620
  have h := fun m : O.valuation c₀ ≤ 1 => w682172.v044035 (d := d) (c₀ := ⟨c₀, (O.valuation_le_one_iff _).1 m⟩) K.sat vb w107538 dom w344057 can w947256 rel π
    (fun q u => (w837908 q).2 (w620991 u)) (fun u z => fl u ((w837908 _).1 z)) w553975 w717005 w794754 red
  exact ⟨le_of_not_gt fun l => l.ne ((O.valuation_eq_one_iff _).1 (h l.le).1), fun a0 v => (h v.le).2 a0⟩

end w675311
