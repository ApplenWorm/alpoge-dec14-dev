import P.M08655
import P.M53216
import P.M54188
import P.M57893

set_option autoImplicit false
noncomputable section
namespace w581521.w608183.w421579
open Matrix Polynomial NumberField
open E (w870640)
open w692049 (w962158)
open W (w039537)
open w926680 (w871141)

section
variable {a b c : Type} {p q n m k : ℕ}
theorem w865032 [Fintype b] {A : Matrix a b ℂ} {B : Matrix b c ℂ} (x : w789840 p A) (y : w789840 q B) : w789840 (p * q) (A * B) := fun i j => by
  rw [Nat.cast_mul, mul_smul, ← Matrix.mul_smul, ← Matrix.smul_mul]
  exact IsIntegral.sum _ fun k _ => (x i k).mul (y k j)
theorem w384788 {A : Matrix a b ℂ} (x : w789840 q A) (σ : w509195) : w789840 q (A.map σ) := fun i j => by
  simpa using (x i j).map (σ : ℂ →+* ℂ).toIntAlgHom
theorem w302712 {ι : Type} {s : Finset ι} {A : ι → Matrix a b ℂ} (x : ∀ i ∈ s, w789840 q (A i)) : w789840 q (∑ i ∈ s, A i) := fun i j => by
  rw [Finset.smul_sum, Matrix.sum_apply]; exact IsIntegral.sum _ fun k m => x k m i j
theorem w936618 {A : w427199 n ℚ} (x : w789840 q (w871141 A)) : ∃ B, w692049.w277309 B = (q : ℚ) • A := by
  choose B h using fun i j => w233927 (r := q * A i j) (by simpa [w871141] using x i j)
  exact ⟨of B, Matrix.ext h⟩
theorem w528135 (A : Matrix (Fin n) (Fin m) ℚ) (B : Matrix (Fin m) (Fin k) ℚ) (y : w295602 k ℝ) : w039537 A (w039537 B y) = w039537 (A * B) y :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (v817012 (Rat.castHom ℝ) A B).symm)
theorem w901414 {U : w508236 n} {x : w295602 n ℚ} : Rat.castHom ℂ ∘ x ∈ v015092 U ↔ x ∈ U :=
  ⟨fun h => w581521.L.w619814.1 (w581521.L.w990276.2 fun φ => by
    simpa [Function.comp_def, w729349] using w581521.L.w101330.1 h (φ ∘ₗ Complex.reLm.restrictScalars ℚ)),
  fun h => Submodule.subset_span ⟨x, h, funext fun i => Complex.ofReal_ratCast _⟩⟩
theorem w121806 {U : w508236 n} {V : Submodule ℂ (w295602 n ℂ)} (h : ∀ x ∈ U, Rat.castHom ℂ ∘ x ∈ V) : v015092 U ≤ V := Submodule.span_le.2 <| by
  rintro _ ⟨x, m, rfl⟩
  exact (congrArg (· ∈ V) (funext fun i => Complex.ofReal_ratCast (x i))).mpr (h x m)
theorem w623076 {D : w063846} {U : w508236 D.n} (h : D.Sub U) : Lie.Sub D.L (v015092 U) := fun x p y r => by
  rw [Lie.w059037, w581521.L.w605519]
  refine neg_mem (w121806 (V := (v015092 U).comap (ad D.L ℂ y).mulVecLin) (fun x p => show ad D.L ℂ y *ᵥ _ ∈ v015092 U from ?_) p)
  rw [w581521.L.w605519]
  refine neg_mem (w121806 (V := (v015092 U).comap (ad D.L ℂ _).mulVecLin) (fun y r => show ad D.L ℂ _ *ᵥ _ ∈ v015092 U from ?_) r)
  rw [← v620471, ← v481252]; exact w901414.2 (h x p y r)
end

variable {D D₁ : w063846} {F : w870640} {ε : w427199 D.n ℂ} {q : ℕ} (b : w708367 D D₁ F ε q)
theorem w828903 (σ : w509195) : b.J'.map σ * w871141 (w622489 ℚ b.ι) = ε.map σ := by
  rw [← w085679 σ, ← v817012, show w871141 (w622489 ℚ b.ι) = w622489 ℂ b.ι from Matrix.ext fun _ _ => Rat.cast_intCast _]
  have := congrArg (b.J' * ·) b.w403562.2.2.2.1
  simp only [← Matrix.mul_assoc, b.w403562.1, b.w403562.2.2.1] at this
  rw [this]
theorem w922456 {A : w476069 D₁.n} {t : GL (Fin D.n) ℂ} (u : b.w938593 A t.1) {p : ℕ} (p0 : 0 < p) (x : w789840 p t.1) (y : w789840 p t⁻¹.1) :
    w962158 (q * (p * q)) A.1 := by
  have H {B : w427199 D₁.n ℚ} {s} (e : b.J' * w871141 B = s * b.J') (x : w789840 p s) := w936618 (A := B) (q := q * (p * q)) (by
    rw [w459969 b (w871141 B)]
    exact w302712 fun σ _ => w865032 (w384788 b.rat.2.2.1 σ) (by rw [← w085679 σ, ← v817012, e]; exact w384788 (w865032 x b.rat.2.2.2.1) σ))
  obtain ⟨B, hB⟩ := H u.2 x
  obtain ⟨B', hB'⟩ := H (B := A⁻¹.1) (by
    rw [← Matrix.one_mul (b.J' * _), ← t.inv_mul, Matrix.mul_assoc, ← Matrix.mul_assoc t.1, ← u.2, Matrix.mul_assoc,
      show w871141 A.1 * w871141 A⁻¹.1 = 1 from (GeneralLinearGroup.map (Rat.castHom ℂ) A).mul_inv, Matrix.mul_one]; rfl) y
  have := b.w910061.2.1
  exact ⟨by positivity, ((isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero, B, B', hB, Matrix.coe_units_inv A ▸ hB'⟩
theorem v249376 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (A : w427199 D.n K) : (b.ext K A).map f = b.ext K' (A.map f) := by
  rw [w708367.ext, ← RingHom.mapMatrix_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RingHom.mapMatrix_apply, v817012, v817012]
  congr 1
  · exact congrArg (· * A.map f) (Matrix.ext fun _ _ => map_intCast f _)
  · exact Matrix.ext fun _ _ => map_intCast f _
theorem w784756 (hE : w745613) (hA : w078328) (hε : ε ∈ w481399 D.L ℂ) (M : ℕ) (M0 : 0 < M) (w654583 : 3 ∣ M) :
    ∀ γ ∈ D.w499190 M, ∃ β ∈ D₁.w499190 M, w622489 ℚ b.ι * w692049.w277309 γ.1 = w692049.w277309 β.1 * w622489 ℚ b.ι := fun γ m => by
  obtain ⟨a, c⟩ := (((hA D).2.1 M _ M0).2 w654583).1 ⟨γ, m, rfl⟩
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ b hε).1 ℚ (Rat.castHom ℂ)
  have e := (hΦ ⟨_, a.1⟩).2.1
  have w253539 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨β, p, r⟩ := (((hA D₁).2.1 M (Φ ⟨_, a.1⟩).1 M0).2 w654583).2 ⟨((hA D₁).1 _ (Φ _).2).2.2 ⟨_, b.w910061.2.2.1.2.2.2.1 _ w253539, by
    rw [w528135, e, ← w528135]; exact b.w910061.2.2.1.2.2.2.1 _ ((((hA D).1 _ a.1).2.1.1 a).2.2.2 _ w253539)⟩, fun l => by
      have H (k : G D.L ℚ) (h : w779333 (w972854 l) 1 (w733344 l k.1).1 ∧ w779333 (w972854 l) |‖(M : ℚ_[l])‖| ((w733344 l k.1).1 - 1)) :
          w779333 (w972854 l) 1 (w733344 l (Φ k).1).1 ∧ w779333 (w972854 l) |‖(M : ℚ_[l])‖| ((w733344 l (Φ k).1).1 - 1) := by
        rw [show (w733344 l (Φ k).1).1 = b.ext _ (w733344 l k.1).1 from (congrArg (Matrix.map · _) (hΦ k).1).trans (v249376 b _ _), w172349]
        exact ⟨w506648 b one_pos.le h.1, w506648 b (abs_nonneg _) h.2⟩
      refine w296541.2 ⟨w498036 _ (Φ _).2, H _ (w296541.1 (c l)).2.1, ?_⟩
      simpa only [map_inv, Subgroup.coe_inv] using H ⟨_, a.1⟩⁻¹ (w296541.1 (c l)).2.2⟩
  rw [← r] at e
  exact ⟨β, p, e.symm⟩

theorem w500139 (fx : ∀ (F : w870640) [FiniteDimensional ℚ F] z, (∀ σ : w509195, w822690 F σ (.refl ℂ) → σ z = z) → z ∈ F) : w209888.w534679 := by
  intro hC hO hT hR hD hB hE hA D w563522
  obtain ⟨w908345, hT⟩ := hT D
  obtain ⟨w229224, hR⟩ := hR D w563522
  obtain ⟨q₀, q0, hC⟩ := hC D.n
  obtain ⟨w930378, hD⟩ := hD ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  obtain ⟨w010438, hB⟩ := hB D w563522 ((D.n + q₀ + 1) ^ (D.n + q₀ + 1))
  refine ⟨w010438, (((w908345 + 2) * w229224 + 2) * w930378 + 2) * w010438 + ((w908345 + 2) * w229224 + (((w908345 + 2) * w229224 + 2) * w930378 + 2) * w010438) + 1, fun y U B am w807418 w382937 => ?_⟩
  obtain ⟨x, 𝔱, δ, tr, le⟩ := hT y U B am w807418 w382937
  obtain ⟨R, q, hq, w022064, dg, w398963⟩ := hR _ _ _ _ _ _ _ tr
  obtain ⟨P0, r1, r2⟩ := w454833 (minpoly.ne_zero_of_finite ℚ δ) q0 w398963
  obtain ⟨M, w717726⟩ : ∃ M : w870640, M = .adjoin ℚ ((minpoly ℚ δ * (X ^ q₀ - C 1)).rootSet ℂ) := ⟨_, rfl⟩
  obtain ⟨⟨S, w459056, hS⟩, fd, rk, cm⟩ := w397363 (d := D.n + q₀) P0 (natDegree_mul_le.trans (by
    rw [natDegree_X_pow_sub_C]; omega)) w022064.pt.2.1 r2 w717726
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ q₀ := ⟨_, Complex.isPrimitiveRoot_exp q₀ q0.ne'⟩
  have w805999 : ζ ∈ M := w717726 ▸ IntermediateField.subset_adjoin _ _ ((r1 ζ).2 (.inr hζ.pow_eq_one))
  have w807300 (j) : w650035 M (R.π j) := fun a c => w717726 ▸ IntermediateField.adjoin.mono ℚ _ _ (fun z m => (r1 z).2 (.inl m)) ((w022064.pr j).2.2.1 a c)
  have w065344 := hζ.ne_zero q0.ne'
  have w837205 (k : ℤ) : IsIntegral ℤ (ζ ^ k) := IsIntegral.of_pow q0 (by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast, hζ.pow_eq_one, _root_.one_zpow]; exact isIntegral_one)
  obtain ⟨F, w951723, mF⟩ : ∃ F : w870640, F ≤ M ∧ ∀ z, z ∈ F ↔ z ∈ M ∧ star z = z := ⟨M ⊓ w840385, inf_le_left, fun _ => Iff.rfl⟩
  have w382447 {A : w427199 D.n ℂ} (p : w650035 M A) (r : A.map (starRingAut : w509195) = A) : w650035 F A := fun a c => (mF _).2 ⟨p a c, congrFun (congrFun r a) c⟩
  haveI : FiniteDimensional ℚ F := .of_injective (IntermediateField.inclusion w951723).toLinearMap (IntermediateField.inclusion w951723).injective
  haveI : NumberField F := ⟨⟩
  haveI : NumberField M := ⟨⟩
  have πs (j) : (R.π j).map (starRingAut : w509195) = R.π (R.w571971 j) := (w022064.pr j).2.2.2.2.1
  have w591753 : v015092 𝔱 ≤ v015092 U := Submodule.span_mono (Set.image_mono le)
  have w582664 {a} (m : a ∈ v015092 U) := w238996 R (fun s p => w623076 am.2.1 s (w591753 p)) m
  obtain ⟨i⟩ : Nonempty (Fin R.m) := not_isEmpty_iff.1 fun e => w563522.1 (w296646 Complex.ofRealHom (((w581521.L.w128633 D.mem
    (w231635 fun a => ((R.w648953 _ (w395087 R le_rfl e.elim)).1 _ (w395087 R le_rfl e.elim)).trans (zero_mulVec a).symm))).trans (v098781 _).symm))
  obtain ⟨ε, hε, e1, e2, w694113⟩ := w331089 R D.mem i
  have w059865 {j} (h : ε *ᵥ R.z j = R.z j) : ε * R.π j = R.π j := w231635 fun a => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 ((R.dec a).2 j)
    rw [← mulVec_mulVec, ← ht, mulVec_smul, h]
  have w033666 (σ : w509195) (g : w822690 F σ (.refl ℂ)) : ε * ε.map σ = ε := (w694113 _ (w543918 σ hε) 1 (by
    have p : (R.π i + R.π (R.w571971 i)) *ᵥ R.z i = R.z i := by
      rw [add_mulVec, (R.w314679 i).2.1, (R.w314679 i).2.2.1 _ fun e => by have := w137249 R i i; rw [e, (R.co i).2.1] at this; omega, add_zero]
    have r : (R.π i + R.π (R.w571971 i)).map σ = R.π i + R.π (R.w571971 i) := w548210 (w382447 (A := R.π i + R.π (R.w571971 i)) (fun a c => add_mem (w807300 _ a c) (w807300 _ a c)) (by
      rw [Matrix.map_add _ (map_add _), πs, πs, w770393 R i, add_comm])) g
    rw [one_smul, ← p, mulVec_mulVec, ← r, ← v817012, mul_add, w059865 e1, w059865 e2])).trans (one_smul _ _)
  obtain ⟨D₁, Y, n1, hY, ⟨b⟩⟩ := hB F ε ⟨inferInstance, fun z m σ => ⟨(mF _).2 ⟨(cm z (w951723 m) σ).1, by
      rw [← (cm z (w951723 m) σ).2, ((mF z).1 m).2]⟩, ((mF z).1 m).2⟩⟩ ((LinearMap.finrank_le_finrank_of_injective
      (f := (IntermediateField.inclusion w951723).toLinearMap) (IntermediateField.inclusion w951723).injective).trans rk)
    (fun a c => fx F _ fun σ g => congrFun (congrFun (show ε.map σ = ε by
      rw [← w033666 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm, v817012, w489005, w848276 D (w543918 σ hε) hε, w033666 σ g,
        w033666 σ.symm fun z m => σ.symm_apply_eq.2 (g z m).symm]) a) c) (w033666 _ w396956)
    (fun z => (R.w314679 i).1 (by rw [← e1, z, zero_mulVec])) hε fun ω c => (w992724 R (fun s _ => c s) i).2.imp (w694113 ω c)
  have w733844 {A : w427199 D.n ℂ} {u : Fin R.m → ℤ} (p : ∀ s ∈ v015092 𝔱, A *ᵥ s = s) (h : ∀ j, A *ᵥ R.z j = ζ ^ u j • R.z j) : w789840 q A := fun a c => by
    rw [w262097 R p h, smul_add]
    refine IsIntegral.add ((isIntegral_natCast q).mul ?_) (w302712 (fun j _ a c => ?_) a c)
    · rw [one_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
    · rw [smul_comm]; exact ((w837205 _).sub isIntegral_one).mul ((w022064.pr j).2.1 a c)
  have : ∀ j, ∃ A : w476069 D₁.n, (D₁.Hom D₁ A.1 ∧ w962158 (Y * (q * Y)) A.1) ∧ ∀ a, (a ∈ U → A.1 *ᵥ w622489 ℚ b.ι *ᵥ a = w622489 ℚ b.ι *ᵥ a) ∧
      (A.1 *ᵥ w622489 ℚ b.ι *ᵥ a = w622489 ℚ b.ι *ᵥ a → R.π j *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = 0 ∨ R.z j ∈ v015092 U) := fun j => by
    obtain ⟨ν, n1, w570428⟩ : ∃ ν, (R.z j ∉ v015092 U → ¬ (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · j)) ∧ ∀ k, R.z k ∈ v015092 U → (q₀ : ℤ) ∣ ν ⬝ᵥ (R.A · k) := by
      by_cases h : R.z j ∈ v015092 U
      · exact ⟨0, fun n => absurd h n, fun _ _ => by simp⟩
      · refine (hC _ (w318323 R) (fun j k => R.A k j) _ j (fun j k => ((R.co k).2.2 j).2) (mt (hO _ _ _ R _ ⟨_, D.mem⟩ (w623076 am.2.1)
          (fun k m => (w582664 (w210872 starRingAut m) _).resolve_left ?_) j) h)).imp fun ν p => ⟨fun _ => p.1, p.2⟩
        rw [← πs, ← v481252, (R.w314679 k).2.1, ← v098781 (starRingAut : w509195)]; exact mt (w296646 _) (R.w314679 k).1
    obtain ⟨t, g, t1, t2⟩ := w758990 R ν w065344
    have w410407 : ∀ s ∈ v015092 U, t.1 *ᵥ s = s := fun s m => w395087 R (W := LinearMap.eqLocus t.1.mulVecLin .id) t1 fun k =>
      (w582664 m k).imp_right fun p => (t2 k).trans (by rw [(hζ.zpow_eq_one_iff_dvd _).2 (w570428 k p), one_smul]; rfl)
    obtain ⟨A, u⟩ := (hE _ _ _ _ _ b hε).2.1 t g (by
      rw [w262097 R t1 t2]
      refine w382447 (fun a c => add_mem (by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]) ?_) ?_
      · rw [Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (sub_mem (zpow_mem w805999 _) (one_mem _)) (w807300 k a c)
      · rw [Matrix.map_add _ (map_add _), v881710]
        refine congrArg _ ((map_sum (starRingAut : w509195).mapMatrix _ _).trans ((Finset.sum_congr rfl fun k _ => Matrix.ext fun a c => ?_).trans
          (Equiv.sum_comp (w770393 R).toPerm _)))
        have := congrFun (congrFun (πs k) a) c
        simp [← this, w137249, dotProduct, ← Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one q0.ne')])
    have fU : ∀ s ∈ v015092 U, w871141 A.1 *ᵥ w871141 (w622489 ℚ b.ι) *ᵥ s = w871141 (w622489 ℚ b.ι) *ᵥ s := fun s m => w374538 b fun σ => by
      rw [mulVec_mulVec, up b u, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, w828903, ← v817012, ← (w306240.1 g).2 _ hε, ← w454989 σ s, ← v481252, ← v481252,
        ← mulVec_mulVec, w410407 _ (w210872 σ.symm m)]
    have rc {k l} (C : Matrix (Fin k) (Fin l) ℚ) (w) : Complex.ofRealHom ∘ w039537 C w = w871141 C *ᵥ (Complex.ofRealHom ∘ w) :=
      (v481252 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _))
    have w362432 := b.w910061.2.2.1.2.2.2.1 y am.1
    refine ⟨A, ⟨(((hA D₁).1 A u.1).2.1.1 (((hA D₁).1 A u.1).2.2 ⟨_, w362432, ?_⟩)).2.2, w922456 b u w022064.pt.2.1 (w733844 t1 t2)
      (w733844 (u := fun k => -(ν ⬝ᵥ (R.A · k))) (fun s m => w282474.1 (inv_mem (w282474.2 (t1 s m)))) fun k => ?_)⟩,
      fun a => ⟨fun m => w296646 (Rat.castHom ℂ) (by rw [v481252, v481252]; exact fU _ (w901414.2 m)), fun e => or_iff_not_imp_right.2 fun n => ?_⟩⟩
    · rwa [w296646 Complex.ofRealHom (x := w039537 A.1 (w039537 _ y)) (y := w039537 _ y) (by
        rw [rc, rc]
        exact fU _ (w581521.L.w101330.2 fun φ => w581521.L.w990276.1 am.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))]
    · rw [_root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ w065344), ← mulVec_smul, ← t2, mulVec_mulVec, t.inv_mul, one_mulVec]
    · have e' : t.1 *ᵥ ε *ᵥ (Rat.castHom ℂ ∘ a) = ε *ᵥ (Rat.castHom ℂ ∘ a) := by
        have p : b.J' * w871141 (w622489 ℚ b.ι) = ε := w828903 b (.refl ℂ)
        rw [← p, ← mulVec_mulVec, mulVec_mulVec _ t.1, ← u.2, ← mulVec_mulVec]
        exact congrArg _ (by have := congrArg (Rat.castHom ℂ ∘ ·) e; simp only [v481252] at this; exact this)
      obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 ((R.dec (ε *ᵥ (Rat.castHom ℂ ∘ a))).2 j)
      have := congrArg (R.π j *ᵥ ·) e'
      simp only [mulVec_mulVec _ (R.π j) t.1] at this
      rw [← (w992724 R (fun s m => by rw [(w306240.1 g).1, t1 s m]) j).1, ← mulVec_mulVec, ← hs, mulVec_smul, t2, smul_comm] at this
      rw [← hs]
      exact by_contra fun z => n1 n ((hζ.zpow_eq_one_iff_dvd _).1 (smul_left_injective ℂ z (this.trans (one_smul _ _).symm)))
  choose A a1 a2 using this
  have w910061 := b.w910061.2.2.1
  have h1 := w857491 le_rfl hq
  have w279962 := b.w910061.2.1
  refine ⟨D₁, w622489 ℚ b.ι, Y, Y * (q * Y), R.m, fun j => (A j).1, b.w910061.1, n1, ⟨w910061.1.imp fun _ p => ⟨p.1, p.2.1.trans w279962, p.2.2⟩, w910061.2⟩,
    w144581 h1 (w857491 (w857491 h1 (hD M F S q rk w459056 w951723 hS)) hY), (a1 i).2.1, a1, fun a => ⟨fun m j => (a2 j a).1 m, fun h => w901414.1 ?_⟩,
    w784756 b hE hA hε⟩
  have m := w395087 R w591753 fun j => (a2 j a).2 (h j)
  obtain ⟨I, hI⟩ := w978337 w910061.2.1
  refine w395087 R w591753 fun j => or_iff_not_imp_right.2 fun n => ?_
  rw [← one_mulVec (_ *ᵥ _), ← v881710 (Rat.castHom ℂ), ← hI, v817012, ← mulVec_mulVec]
  refine (congrArg _ (w374538 b fun σ => ?_)).trans (mulVec_zero _)
  have := (w582664 (w210872 σ m) j).resolve_right n
  rw [v481252, mulVec_mulVec, ← (w992724 R (fun s _ => w543918 σ hε s) j).1, ← w828903 b, show σ ∘ Rat.castHom ℂ ∘ a = Rat.castHom ℂ ∘ a from
    funext fun _ => map_ratCast σ _, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact this.trans (mulVec_zero _).symm
end w581521.w608183.w421579
