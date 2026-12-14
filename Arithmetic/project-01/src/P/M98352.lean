import P.M83250
import P.M06746
import P.M32552
import P.M83881
import P.M85115
import P.M85219
set_option autoImplicit false

namespace w249175.P.w894192
open w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix CategoryTheory AlgebraicGeometry w249175.P.w910407
variable {g h : ℕ}

theorem w884758 {J : Type} [Fintype J] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → J → ℂ} (w420966 : w457959 (RingHom.id ℂ) Λ X) : w056596 Λ X := by
  intro I _ β ⟨d, n0, w855738⟩ p p0 p' w888094 h
  obtain ⟨K, w067778, hK⟩ := w420966.w115587
  have co : v144735 (ι := fun _ : Unit => J) Set.univ fun _ => X := by
    refine ⟨isOpen_univ, isPreconnected_univ, fun _ => w464246 w420966.diff, fun u _ _ => w420966.ne u, ⟨K, w067778, Set.subset_univ _, fun u _ => ?_⟩, fun u _ v r => ?_⟩
    · obtain ⟨w, m, l⟩ := hK u
      exact ⟨w, m, fun _ => (w420966.inj _ _).2 l⟩
    · obtain ⟨c, r⟩ := r ()
      exact w420966.w729444 u v c r
  obtain ⟨S, hS⟩ := v144735.w916092 (ι := fun _ : Bool => J ⊕ I) (f := fun b z => v157470 (X z) (β z) b) co (fun b => w464246 (w201695 w420966.diff d b))
    (fun u _ => w194760 (w420966.ne u) (n0 u)) ⟨K, w067778, Set.subset_univ _, fun u _ => by
      obtain ⟨w, m, l⟩ := hK u
      have := w855738 w _ l
      rw [add_sub_cancel] at this
      exact ⟨w, m, w756523.2 ⟨(w420966.inj _ _).2 l, this⟩, fun _ => (w420966.inj _ _).2 l⟩⟩
  obtain ⟨z, -, hz⟩ := (hS (v157470 p p') (w194760 p0 w888094)).1 fun c m hm => by
    obtain ⟨m', a, a'⟩ := pull m c
    exact (a p p').symm.trans (h m' fun z s s' => (a' _ _ s s').trans
      ((hS (v157470 (X z) (β z)) (w194760 (w420966.ne z) (n0 z))).2 ⟨z, trivial, fun _ => ⟨1, (one_smul _ _).symm⟩⟩ (fun b => c b * cond b s s') m hm))
  exact ⟨z, w756523.1 hz⟩

theorem ext {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : w421579 Ω) (o' : w421579 W) {f : w811617 (Fin g) → w811617 (Fin h)} (l : w270328 Ω W f) :
    ∃ (L : V (Fin g) →ₗ[ℝ] V (Fin h)) (N : Matrix (Fin h) (Fin g) ℂ), (∀ a, L (v382633 a) = v382633 (f a)) ∧ ∀ b, w443008 W (L b) = N *ᵥ w443008 Ω b := by
  obtain ⟨N, hN⟩ := l
  obtain ⟨P, hP⟩ := v658437.v132842 o
  obtain ⟨P', hP'⟩ := v658437.v132842 o'
  have k : ∀ b, P' ((P'.symm.toLinearMap ∘ₗ N.mulVecLin.restrictScalars ℝ ∘ₗ P.toLinearMap) b) = N *ᵥ w443008 Ω b := fun b =>
    (P'.apply_symm_apply _).trans (congrArg (N *ᵥ ·) (hP b).symm)
  exact ⟨_, N, fun a => P'.injective ((k _).trans ((hN a).symm.trans (hP' _))), fun b => (hP' _).trans (k b)⟩

theorem w605878 {K : w870640} (A : w589644 K) {e : Q →+* ℂ} {σ : ℂ ≃+* ℂ} (k : ∀ z ∈ K, σ (e z) = e z) (γ : v419327 K) (r : ∀ z, σ (e z) = e (γ.1 z)) (P : v790910.w207321 A) :
    w391106 A k (v790910.w300491.map A e rfl P) = v790910.w300491.map A e rfl (γ • P) := by
  refine v790910.w300491.ext ?_
  show Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ Spec.map (CommRingCat.ofHom e) ≫ P.v207258 = Spec.map (CommRingCat.ofHom e) ≫ Spec.map (CommRingCat.ofHom (γ.1 : Q →+* Q)) ≫ P.v207258
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    show (σ : ℂ →+* ℂ).comp e = e.comp (γ.1 : Q →+* Q) from RingHom.ext r]

theorem v992182 (w124499 : w778952) {K : w186652} [NumberField K] {A : w439130.w611278.w864268 K} {m : ℕ} (c : v106995 A m) {e : Q →+* ℂ} {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ}
    {j : V (Fin A.dim) →+ w632472 (w691979 A) e} (t : w062698 (w691979 A) Ω j) : Function.Surjective j ∧ ∃ Θ : (Fin A.dim → ℂ) → Fin m → ℂ, Differentiable ℂ Θ ∧ (∀ z, Θ z ≠ 0) ∧
      (∀ a a', j a = j a' → ∃ κ : ℂ, Θ (w443008 Ω a) = κ • Θ (w443008 Ω a')) ∧ ∀ (σ : ℂ ≃+* ℂ) (k : ∀ z ∈ K, σ (e z) = e z) a a', w224615 σ (Θ (w443008 Ω a)) (Θ (w443008 Ω a')) ↔ w391106 (w691979 A) k (j a) = j a' := by
  obtain ⟨U, t', u, N₀, x, d₀, hj⟩ := t.exp
  let mem : w632472 (w691979 A) e → Fin m → Prop := fun P j => ⊤ ≤ P.v207258 ⁻¹ᵁ c.U j
  let val : w632472 (w691979 A) e → Fin m → Fin m → ℂ := fun P j i => v790910.ev P.v207258 (c.U j) (c.s j i)
  have h0 : ∀ P, ∃ j, mem P j := fun P => w078161.w511153 P.v207258 c.U c.cover
  have h1 : ∀ P j, mem P j → val P j j = 1 := fun P j p => (congrArg (v790910.ev P.v207258 (c.U j)) (c.self j)).trans (w078161.w501216 P.v207258 _ p)
  have h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i := fun P j i p n => w078161.w206100 P.v207258 p (c.s j i) n (c.inf i j)
  have h3 : ∀ P i j k, mem P i → mem P j → val P j k = val P j i * val P i k := fun P i j k p q =>
    c.mul ℂ (e.comp (algebraMap K Q)) P i j k p q
  have h4 : ∀ P P' j, mem P j → mem P' j → (∀ i, val P j i = val P' j i) → P = P' := fun P P' j p q h =>
    c.inj ℂ (e.comp (algebraMap K Q)) P P' j p q h
  obtain ⟨-, N, -, -, Λ, H, ϑ, -, dt, -, -, -, -, -, -, -, w589363, -, t2, -, w748634⟩ :=
    w078161.tor w124499 u (v790910.w413205 K (w691979 A) U t' _ u x) mem val h0 h1 h2 h3 h4 fun j i => x.w499379 (c.U j) (c.s j i)
  have w874698 : ∀ a i, mem (j a) i → ∃ κ : ℂ, κ ≠ 0 ∧ ϑ (N⁻¹ *ᵥ (N₀ *ᵥ w443008 Ω a)) = κ • val (j a) i := fun a i => by
    have := w748634 (N⁻¹ *ᵥ (N₀ *ᵥ w443008 Ω a)) i
    rwa [mulVec_mulVec _ N, mul_nonsing_inv _ dt.isUnit, one_mulVec, ← hj] at this
  refine ⟨fun P => ?_, fun z => ϑ (N⁻¹ *ᵥ (N₀ *ᵥ z)), w589363.diff.comp ((w828014 _).comp (w828014 _)), fun _ => t2 _,
    fun a a' o => (w622782 (σ := .refl ℂ) h0 h1 h2 h4 w874698 (S := id) (fun _ _ p => ⟨p, fun _ => rfl⟩) a a').2 o,
    fun σ k => w622782 h0 h1 h2 h4 w874698 (S := w391106 (w691979 A) k) fun P i p => (w078161.w053718 (w691979 A) (σ : ℂ →+* ℂ) _ P (U := c.U i) p).imp_right fun q l => q (c.s i l)⟩
  obtain ⟨w, rfl⟩ := x.surj P
  obtain ⟨z, rfl⟩ := w078161.w020667 d₀ w
  obtain ⟨P, hP⟩ := v658437.v132842 t.sg
  exact ⟨P.symm z, by rw [hj, hP, P.apply_symm_apply]⟩

end w249175.P.w894192
