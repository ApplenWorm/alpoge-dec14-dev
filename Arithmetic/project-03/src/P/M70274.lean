import P.M95514

noncomputable section
namespace w439130.w611278.w561494.w911207
open CategoryTheory Limits AlgebraicGeometry MvPolynomial w595962

variable {O ι F : Type} [CommRing O] [Field F] {f : MvPolynomial ι O} (M : w405970 (Ideal.span {f}))

abbrev v036195 (k : ι) (q : MvPolynomial ι O) : Type := Localization.Away (M.w754557 k q)

def w546738 (k : ι) (p : ι → MvPolynomial ι O) (i : ι) : MvPolynomial ι O →+* v036195 M k (p i) :=
  eval₂Hom ((algebraMap (M.ring k) (v036195 M k (p i))).comp ((M.w754557 k).comp C))
    fun j => IsLocalization.Away.invSelf (M.w754557 k (p i)) * algebraMap _ _ (M.w754557 k (p j))

abbrev w189907 (k : ι) (q : MvPolynomial ι O) : Spec (.of (v036195 M k q)) ⟶ M.space.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (M.ring k) (v036195 M k q))) ≫ M.w667821 k

theorem w902172 {k : ι} (a : M.ring k →+* F) (q : MvPolynomial ι O) :
    a (M.w754557 k q) = eval₂ (a.comp ((M.w754557 k).comp C)) (fun i => a (M.w754557 k (X i))) q :=
  RingHom.congr_fun (show a.comp (M.w754557 k) = eval₂Hom _ _ from ringHom_ext (by simp) (by simp)) q

theorem w899264 {k i : ι} {p : ι → MvPolynomial ι O} (t : v036195 M k (p i) →+* F) :
    ∃ e y, w115927 M (Spec.map (CommRingCat.ofHom t) ≫ w189907 M k (p i)) e y ∧ eval₂ e y (p i) ≠ 0 ∧
      t.comp (w546738 M k p i) = eval₂Hom e ((eval₂ e y (p i))⁻¹ • fun j => eval₂ e y (p j)) := by
  have one := congrArg t (IsLocalization.Away.mul_invSelf (S := v036195 M k (p i)) (M.w754557 k (p i)))
  rw [map_mul, map_one] at one
  refine ⟨_, _, ⟨k, 1, t.comp (algebraMap _ _), by rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc],
    fun _ => (RingHom.comp_apply _ ((M.w754557 k).comp C) _).symm, fun _ => (one_mul _).symm⟩, ?_, ?_⟩
  · rw [← w902172]
    exact left_ne_zero_of_mul_eq_one one
  · simp only [← w902172]
    exact ringHom_ext (by simp [w546738]) fun j => by simp [w546738, eq_inv_of_mul_eq_one_right one]

theorem w712006 {Q : Spec (.of F) ⟶ M.space.left} {e : O →+* F} {y : ι → F} (h : w115927 M Q e y) {c : F} (hc : c ≠ 0) :
    w115927 M Q e (c • y) := by
  obtain ⟨k, u, α, h₁, h₂, h₃⟩ := h
  exact ⟨k, Units.mk0 c hc * u, α, h₁, h₂, fun i => by simp [h₃, mul_assoc]⟩

theorem v357690 : v006515 := by
  intro O ι _ f d₀ M hf hP N d p red hp h
  have := M.proper
  have w684590 : ∀ k α i, w546738 M k (p α) i f = 0 := fun k α i => by
    have : IsReduced (Spec (.of (v036195 M k (p α i)))) := isReduced_of_isOpenImmersion (w189907 M k (p α i))
    have : _root_.IsReduced (v036195 M k (p α i)) := (affine_isReduced_iff (.of _)).1 this
    refine (nilpotent_iff_mem_prime.2 fun J w513829 => ?_).eq_zero
    obtain ⟨e, y, w419520, -, q⟩ := w899264 M (algebraMap (v036195 M k (p α i)) J.ResidueField)
    obtain ⟨y₀, w971534, -⟩ := (hP _ _).2 e y w419520
    obtain ⟨⟨z, w001209, hz⟩, -⟩ := h _ e y y₀ w971534
    obtain ⟨t, ht⟩ := hz α
    rw [← Ideal.algebraMap_residueField_eq_zero, ← RingHom.comp_apply, q, ht, smul_smul, coe_eval₂Hom,
      w123946.w670572 e hf, w001209, mul_zero]
  choose u hu using fun k α i => M.lift i _ (w546738 M k (p α) i)
    (by rw [w546738, eval₂Hom_X', mul_comm, IsLocalization.Away.mul_invSelf]) fun q hq =>
      (Ideal.span_le (I := RingHom.ker _)).2 (Set.singleton_subset_iff.2 (w684590 k α i)) hq
  have val : ∀ (F : Type) [Field F] k α i (t : Spec (.of F) ⟶ Spec (.of (v036195 M k (p α i)))) e y β,
      w115927 M (t ≫ w189907 M k (p α i)) e y → (fun j => eval₂ e y (p β j)) ≠ 0 →
        w115927 M (t ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.w667821 i) e fun j => eval₂ e y (p β j) := by
    intro F _ k α i t e y β w736511 ne
    obtain ⟨t, rfl⟩ := Spec.map_surjective t
    obtain ⟨e', y', w419520, n, q⟩ := w899264 M t.hom
    obtain ⟨y₀, w971534, b₀, pr⟩ := (hP _ _).2 e y w736511
    obtain rfl : e' = e := congrArg CommRingCat.Hom.hom (Spec.map_injective (((hP _ _).2 e' y' w419520).2.2.1.symm.trans b₀))
    obtain ⟨c, rfl⟩ := (pr _ _ w419520).1 rfl
    obtain ⟨⟨z, -, hz⟩, -⟩ := h _ e' y y₀ w971534
    obtain ⟨s, hs⟩ := hz α
    obtain ⟨r, hr⟩ := hz β
    have v : ∀ j, eval₂ e' (c • y) (p α j) = c ^ d α * s * z j := fun j => by
      rw [w123946.w670572 e' (hp α j), congrFun hs j, mul_assoc]
      rfl
    have z₀ := right_ne_zero_of_mul (v i ▸ n)
    have a₀ := left_ne_zero_of_mul (v i ▸ n)
    rw [← hu] at q
    rw [hr] at ne ⊢
    refine w712006 M ⟨i, Units.mk0 _ z₀, t.hom.comp (u k α i), by
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]; rfl, fun o => ?_, fun j => ?_⟩ (left_ne_zero_of_smul ne)
    · exact (RingHom.congr_fun q _).trans (eval₂Hom_C _ _ _)
    · rw [show (t.hom.comp (u k α i)) _ = _ from RingHom.congr_fun q _, eval₂Hom_X', Pi.smul_apply, v, v, smul_eq_mul,
        Units.val_mk0, inv_mul_eq_div, mul_div_mul_left _ _ a₀, mul_div_cancel₀ _ z₀]
  have fac : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left) e y α, w115927 M Q e y →
      (fun j => eval₂ e y (p α j)) ≠ 0 → ∃ k i t, Q = t ≫ w189907 M k (p α i) := by
    rintro F _ _ e y α ⟨k, c, a, rfl, h₂, h₃⟩ ne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
    obtain rfl : a.comp ((M.w754557 k).comp C) = e := RingHom.ext h₂
    rw [show y = (c : F) • fun i => a (M.w754557 k (X i)) from _root_.funext h₃, w123946.w670572 _ (hp α i), ← w902172] at hi
    exact ⟨k, i, Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift _ (right_ne_zero_of_mul hi).isUnit)), by
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp]⟩
  have some : ∀ (F : Type) [Field F] (Q : Spec (.of F) ⟶ M.space.left), ∃ e y α, w115927 M Q e y ∧
      (fun j => eval₂ e y (p α j)) ≠ 0 := fun F _ Q => by
    obtain ⟨e, y, w736511⟩ := (hP F Q).1
    obtain ⟨y₀, w971534, -⟩ := (hP F Q).2 e y w736511
    obtain ⟨α, hα⟩ := (h F e y y₀ w971534).2
    exact ⟨e, y, α, w736511, Function.ne_iff.2 hα⟩
  have base : ∀ k α i, (Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.w667821 i) ≫ M.space.hom =
      w189907 M k (p α i) ≫ M.space.hom := fun k α i => by
    rw [Category.assoc, Category.assoc, M.w474781, M.w474781, w807688.w756521, w807688.w756521, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← RingHom.comp_assoc, hu, w546738,
      eval₂Hom_comp_C]
  let 𝒰 : M.space.left.OpenCover := Scheme.Cover.mkOfCovers (ι × Fin N × ι) _ (fun a => w189907 M a.1 (p a.2.1 a.2.2))
    fun x => by
      obtain ⟨e, y, α, w736511, ne⟩ := some _ (M.space.left.fromSpecResidueField x)
      obtain ⟨k, i, t, ht⟩ := fac _ _ e y α w736511 ne
      exact ⟨(k, α, i), t default, by
        rw [← Scheme.Hom.comp_apply, ← ht]
        exact Scheme.fromSpecResidueField_apply _ _⟩
  have agree : ∀ k α i l β j, pullback.fst (w189907 M k (p α i)) (w189907 M l (p β j)) ≫
      Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.w667821 i =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.w667821 j := fun k α i l β j => by
    have := isReduced_of_isOpenImmersion (pullback.fst (w189907 M k (p α i)) (w189907 M l (p β j)) ≫ w189907 M k (p α i))
    refine ext_of_fromSpecResidueField_eq _ _ M.space.hom _ dense_univ (fun x _ => ?_) ?_
    · have key : ∀ (F : Type) [Field F] (t : Spec (.of F) ⟶ pullback (w189907 M k (p α i)) (w189907 M l (p β j))),
          (t ≫ pullback.fst _ _) ≫ Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.w667821 i =
            (t ≫ pullback.snd _ _) ≫ Spec.map (CommRingCat.ofHom (u l β j)) ≫ M.w667821 j := fun F _ t => by
        obtain ⟨e, y, γ, w736511, ne⟩ := some F ((t ≫ pullback.fst _ _) ≫ w189907 M k (p α i))
        have v₁ := val F k α i _ e y γ w736511 ne
        rw [Category.assoc t, pullback.condition, ← Category.assoc t] at w736511
        exact (((hP F _).2 _ _ (val F l β j _ e y γ w736511 ne)).2.2.2 _ _ v₁).2 ⟨1, (one_smul _ _).symm⟩
      exact (Category.assoc _ _ _).symm.trans ((key _ (Scheme.fromSpecResidueField _ x)).trans (Category.assoc _ _ _))
    · rw [Category.assoc, Category.assoc (pullback.snd _ _), base, base, pullback.condition_assoc]
  obtain ⟨g, hg⟩ : ∃ g : M.space.left ⟶ M.space.left, ∀ k α i,
      w189907 M k (p α i) ≫ g = Spec.map (CommRingCat.ofHom (u k α i)) ≫ M.w667821 i :=
    ⟨𝒰.glueMorphisms (fun a => Spec.map (CommRingCat.ofHom (u a.1 a.2.1 a.2.2)) ≫ M.w667821 a.2.2)
      fun a b => agree a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2, fun k α i => 𝒰.ι_glueMorphisms _ _ (k, α, i)⟩
  refine ⟨Over.homMk g (𝒰.hom_ext _ _ fun a => (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ M.space.hom) (hg a.1 a.2.1 a.2.2)).trans (base a.1 a.2.1 a.2.2))), fun F _ Q e y α w736511 ne => ?_⟩
  obtain ⟨k, i, t, rfl⟩ := fac F Q e y α w736511 ne
  change w115927 M (_ ≫ g) e _
  rw [Category.assoc t, hg]
  exact val F k α i t e y α w736511 ne

end w439130.w611278.w561494.w911207
