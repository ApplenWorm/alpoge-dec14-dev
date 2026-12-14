import P.M02876
import P.M20762
import P.M10078
import P.M23145
import P.M68655
set_option autoImplicit false

noncomputable section
open MvPolynomial Set IsLocalRing w341306 w341306.w618655 w675311.E w675311.w403748

namespace w675311.W
namespace w882381
variable {N n d a b σ D : ℕ} {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (v288669 N K)}

theorem hom (h : ∀ f ∈ I, ∀ m, homogeneousComponent m f ∈ I) : ∀ f ∈ I.comap (map O.subtype), ∀ m, homogeneousComponent m f ∈ I.comap (map O.subtype) :=
  fun f p m => Ideal.mem_comap.2 (by rw [w440814]; exact h _ p m)

theorem v537254 [CharZero K] [IsAlgClosed K] (o : v119115) (la : v602443) (sr : w157996) (w779923 : v897839)
    (w271599 : ∀ c ≤ σ, ∀ (F L : Type) [Field F] [CharZero F] [Field L] [Algebra F L] (G : Fin c → v288669 c F) (x : Fin c → L) (t : v288669 c F),
      (∀ j, (G j).totalDegree ≤ σ ∧ aeval x (G j) = 0) → aeval x (v015178 G id id) ≠ 0 → t.totalDegree ≤ 1 →
        ∃ χ : Polynomial F, χ ≠ 0 ∧ χ.natDegree ≤ D ∧ Polynomial.aeval (aeval x t) χ = 0)
    (le : N + d ≤ σ) (w457948 : w887255 n d a b I) {κ : Fin (N - (n + 1)) → Fin N} (i : κ.Injective)
    (w379032 : ∀ (k : Type) [Field k] (φ : ResidueField O →+* k) z, w662836 (I.comap (map O.subtype)) (φ.comp (residue O)) z → ∃ l ∉ range κ, z l ≠ 0)
    {x : Fin N → ResidueField O} (x0 : x ≠ 0)
    (ta : w662836 (I.comap (map O.subtype)) (residue O) x → ∀ v ∈ v466447 (I.comap (map O.subtype)) (residue O) x, (∀ l ∉ range κ, v l = 0) → v = 0)
    (va : ∀ f ∈ I.comap (map O.subtype), f.IsHomogeneous D → eval₂ (residue O) x f = 0) : w662836 (I.comap (map O.subtype)) (residue O) x ∧
      ∃ G : Fin (N - (n + 1)) → v288669 N O, (∀ j, G j ∈ I.comap (map O.subtype) ∧ (G j).IsHomogeneous D) ∧ eval₂ (residue O) x (v015178 G id κ) ≠ 0 := by
  classical
  have := v417229 O
  obtain ⟨w942729, hI, -⟩ := (la N n K I).1 d a b w457948
  have nN := ((la N n K I).2 w942729).2.2 inferInstance
  have w790517 : I = v609327 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) := Ideal.ext w457948.cut
  obtain ⟨P, pr, hP, ln⟩ := w457948.integral K (RingHom.id K)
  obtain rfl : P = I := Ideal.ext fun f => by
    rw [hP, show (map (RingHom.id K) : v288669 N K →+* v288669 N K) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id, ← v191352.w143180, w790517, v191352.w182079]
  obtain ⟨L, _, _, ξ, w902116, hξ⟩ := w630204 P
  have on : w662836 P (algebraMap K L) ξ := ⟨fun z => X_ne_zero (R := K) (⟨0, by omega⟩ : Fin N) (ln _ ((hξ _).2 (by simp [z])) (isHomogeneous_X _ _)), fun f m => (hξ f).1 m⟩
  have w513829 : ∀ f, f ∈ P.comap (map O.subtype) ↔ aeval ξ (map O.subtype f) = 0 := fun f => hξ _
  have w683407 : ∀ f, eval₂ ((algebraMap K L).comp O.subtype) ξ f = aeval ξ (map O.subtype f) := fun f => (eval₂_map _ _ _ _).symm
  have it := w779923 N O L ((algebraMap K L).comp O.subtype) _ (range κ)ᶜ ξ (hom hI) (fun f m => (w683407 f).trans ((w513829 f).1 m)) w379032
  obtain ⟨Z, w118882, w512847⟩ := w312980 _ (residue O) x it
  rw [show range ((algebraMap K L).comp O.subtype) = algebraMap K L '' O from Set.ext fun y =>
    ⟨fun ⟨u, e⟩ => ⟨u, u.2, e⟩, fun ⟨u, m, e⟩ => ⟨⟨u, m⟩, e⟩⟩] at it
  obtain ⟨w, li, hw⟩ := w942729.smooth L _ ξ on.1 on.2
  have lF : Subring.closure (algebraMap K L '' O ∪ ξ '' (range κ)ᶜ) ≤ (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)).toSubring := Subring.closure_le.2
    (union_subset (image_subset_iff.2 fun u _ => IntermediateField.algebraMap_mem _ u) (IntermediateField.subset_adjoin K _))
  obtain ⟨inj, w465623⟩ := v456095 o.derive o.w643805 i w902116 (by omega) li (fun v m f z => hw.le m f ((hξ f).2 z)) fun l =>
    ((it l).map_of_comp_eq (T := IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) ((Subring.subtype _).codRestrict _ fun u => lF u.2) (RingHom.id L) rfl).isAlgebraic
  obtain ⟨G, mG, w327731⟩ := w594809 (algebraMap K L) ξ {g | g ∈ P ∧ g.IsHomogeneous d} i fun v h => inj v (hw.ge (by
    have s : Ideal.span {g | g ∈ P ∧ g.IsHomogeneous d} ≤ v191352.w420966 (algebraMap K L) ξ v := Ideal.span_le.2 fun f m => (v191352.w191185 _ _ _ f).2 ⟨on.2 f m.1, h f m⟩
    rw [w790517, v191352.w893019 _ _ _ ⟨on.1, fun f m => ((v191352.w191185 _ _ _ f).1 (s m)).1⟩]
    exact fun f m => ((v191352.w191185 _ _ _ f).1 (s m)).2))
  obtain ⟨θ, hθ⟩ := v384309 (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) i fun l m => IntermediateField.subset_adjoin K _ ⟨l, m, rfl⟩
  have : CharZero (IntermediateField.adjoin K (ξ '' (range κ)ᶜ)) := algebraRat.charZero _
  obtain ⟨l, xl⟩ := Function.ne_iff.1 x0
  have one : ∀ s : Fin N → ResidueField O, (∀ u ∈ (· - x) '' Z, ∑ i, s i * u i = 0 → u = 0) → w662836 (P.comap (map O.subtype)) (residue O) x ∧
      ∃ f, (f ∈ P.comap (map O.subtype) ∧ f.IsHomogeneous D) ∧ ∃ u ≠ 0, ∀ j, eval₂ (residue O) x (pderiv (κ j) f) = u * s (κ j) := fun s hs => by
    choose t ht using fun l => residue_surjective (s l)
    obtain ⟨χ, w013014, w917545, w426893⟩ := w271599 _ (by omega) _ L (fun j => θ (G j)) (ξ ∘ κ) (θ (∑ l, C (t l : K) * X l))
      (fun j => ⟨(hθ _).2.1.trans ((mG j).2.totalDegree_le.trans (by omega)), (hθ _).1.trans ((hξ _).1 (mG j).1)⟩)
      (by
        rw [show v015178 (fun j => θ (G j)) id id = θ (v015178 G id κ) from (congrArg Matrix.det (Matrix.ext fun p q => (hθ (G p)).2.2 q)).trans (θ.map_det _).symm, (hθ _).1]
        exact w327731)
      ((hθ _).2.1.trans (IsHomogeneous.sum _ _ 1 fun l _ => isHomogeneous_C_mul_X _ l).totalDegree_le)
    rw [(hθ _).1, show aeval ξ (∑ l, C (t l : K) * X l : v288669 N K) = ∑ l, (t l : K) • ξ l by simp [Algebra.smul_def]] at w426893
    obtain ⟨f, w187845, m, w401937, hf, f1, f2⟩ := sr N _ D K L O ξ κ _ t x χ w513829 (hom hI) w465623 it w013014 w917545 w426893 fun k _ φ z p q r => by
      obtain ⟨y, my, rfl⟩ := w512847 k φ z (fun f e => p f ((w513829 f).2 ((w683407 f).symm.trans e))) q
      rw [sub_eq_zero.1 (hs _ ⟨y, my, rfl⟩ (φ.injective (by simpa [ht] using r)))]
    have mF : X l ^ (D - m) * f ∈ P.comap (map O.subtype) ∧ (X l ^ (D - m) * f).IsHomogeneous D :=
      ⟨Ideal.mul_mem_left _ _ w187845, by simpa [Nat.sub_add_cancel w401937] using (isHomogeneous_X_pow l (D - m)).mul hf⟩
    have z := va _ mF.1 mF.2
    rw [eval₂_mul, eval₂_pow, eval₂_X] at z
    replace z := (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ xl)
    have w148394 : w662836 (P.comap (map O.subtype)) (residue O) x := ⟨x0, fun g p => by_contra fun q => f1 ⟨g, p, q⟩ z⟩
    obtain ⟨H, w883187, w797778⟩ := w594809 (residue O) x (P.comap (map O.subtype)) i (ta w148394)
    obtain ⟨u, u0, hu⟩ := f2 H w883187 w148394.2 w797778
    refine ⟨w148394, _, mF, x l ^ (D - m) * u, mul_ne_zero (pow_ne_zero _ xl) u0, fun j => ?_⟩
    rw [pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, z, hu, ht, eval₂_pow, eval₂_X]
    ring
  obtain ⟨s₀, h₀⟩ := v207764 (w118882.image (· - x))
  obtain ⟨s, hs, w398810⟩ := w873302 (w118882.image (· - x)) i
  choose f w187845 u u0 hu using fun p => (one _ (hs p)).2
  refine ⟨(one _ h₀).1, f, w187845, ?_⟩
  rw [show eval₂ (residue O) x (v015178 f id κ) = (Matrix.of fun p j => u p * (Matrix.of fun p j => s p (κ j)) p j).det from
    ((eval₂Hom (residue O) x).map_det _).trans (congrArg Matrix.det (Matrix.ext hu)), Matrix.det_mul_column]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun p _ => u0 p) w398810
end w882381
open w882381

theorem w181397 : v119115 → w087046 → v602443 → w146744 → w157996 → v612951 → v897839 → w850430 := by
  rintro o e la ⟨c, cc, w271599⟩ sr w613781 w779923
  refine ⟨fun σ => σ + c σ, ((e id c).2 Computable.id cc).1, fun σ => ⟨Nat.le_add_right _ _, fun N n d a b K _ _ O I le w457948 w942729 cl x x0 va => ?_⟩⟩
  have := v417229 O
  have w582664 := o.subst
  have w513829 := hom (O := O) ((la N n K I).1 d a b w457948).2.1
  have nN := ((la N n O _).2 w942729).2.2 inferInstance
  obtain ⟨w, li, hw⟩ : ∃ w : Fin (n + 1) → Fin N → ResidueField O, LinearIndependent (ResidueField O) w ∧ (w662836 (I.comap (map O.subtype)) (residue O) x →
      (Submodule.span (ResidueField O) (range w) : Set _) = v466447 (I.comap (map O.subtype)) (residue O) x) := by
    by_cases h : w662836 (I.comap (map O.subtype)) (residue O) x
    · exact (w942729.smooth _ _ x h.1 h.2).imp fun w p => ⟨p.1, fun _ => p.2⟩
    · exact ⟨_, (Pi.basisFun (ResidueField O) (Fin N)).linearIndependent.comp _ (Fin.castLE_injective nN), fun p => absurd p h⟩
  obtain ⟨g', κ, i, w379032, ta⟩ := w613781 N n _ _ w (((la N n O _).2 w942729).2.1 _ (residue O)) (fun f p m => by
    obtain ⟨f, q, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 p
    rw [← w440814]
    exact Ideal.mem_map_of_mem _ (w513829 f q m)) li
  obtain ⟨g, rfl⟩ := lift g'
  have mv : (move (Matrix.GeneralLinearGroup.map O.subtype g) I).comap (map O.subtype) = move g (I.comap (map O.subtype)) := Ideal.ext fun f => by
    rw [Ideal.mem_comap, w029086.w618170 w582664, w029086.w618170 w582664, Ideal.mem_comap, ((w582664 N O f).2.2.2.2.2.1 K O.subtype).1, ← map_inv]
    rfl
  have w507285 : (g.val.map (residue O)).mulVec ((g⁻¹.val.map (residue O)).mulVec x) = x := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  have k := v537254 (D := σ + c σ) (O := O) (x := (g⁻¹.val.map (residue O)).mulVec x) o la sr w779923
    (fun r h F L _ _ _ _ G y t p q s => (w271599 σ r h F L G y t p q s).imp fun χ u => ⟨u.1, u.2.1.trans (Nat.le_add_left _ _), u.2.2⟩) le
    ((o.w298628 N n a b K I (Matrix.GeneralLinearGroup.map O.subtype g)).2 d w457948) i
  rw [mv] at k
  obtain ⟨w148394, G, mG, w327731⟩ := k (fun k _ φ z p => w379032 k φ z (by rw [← w029086.w052304 w582664]; exact (v191352.w164572 _ _ φ z).2 p))
    (fun z => x0 (by rw [← w507285, z, Matrix.mulVec_zero])) (fun p v q => ta v (by
      rw [w029086.w050458 w582664, w507285] at p
      rw [w029086.w149346 w582664, w507285, ← hw p] at q
      exact q)) fun f p q => by
      rw [← w029086.w891166]
      exact va _ ((w029086.w618170 w582664 g _ f).1 p) ((w582664 N O f).2.2.1 _ _ q)
  rw [w029086.w050458 w582664, w507285] at w148394
  obtain ⟨κ', h⟩ := w456837.w417545 _ x w582664 g⁻¹ w327731
  exact ⟨w148394, _, κ', fun j => ⟨(w029086.w618170 w582664 g _ _).1 (mG j).1, (w582664 N O _).2.2.1 _ _ (mG j).2⟩, h⟩
end w675311.W
