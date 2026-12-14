module
public import P.M45519
public import P.M97547
public import P.M21006
public import P.M43467
public import P.M91400
public import P.M90016
public import P.M44924
public import P.M35996

@[expose] public section

noncomputable section
namespace w387988.w430892
open w439130.V.w618655 w334195

theorem w637655 : w334195 := by
  intro _ G G' w513829 hT w378007 w190408 w731079 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hbasis
  classical
  have hG : w767388 G := w513829.1
  have w922230 : Lift G G' := w513829.lift
  obtain ⟨_, w270241, -⟩ := id hS
  have hr : S.r + 1 ≤ g := w270241.2.2.2.1
  have w695476 : S.ω.g ≤ g := w270241.2.2.2.2.2.1
  have w974735 : ∀ {x i : ℕ}, x ≤ G^[i] g → i ≤ 99 → x ≤ G' g := fun hx hi => w922230.le hx hi
  obtain ⟨C, ⟨Γ⟩⟩ := w378007 S g θ hS Ω P o ξ T hP hbasis
  have : IsScalarTower S.k C Ω := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply S.k S.E Ω, IsScalarTower.algebraMap_apply S.k S.E C,
      ← IsScalarTower.algebraMap_apply S.E C Ω]
  obtain ⟨Q, η, H, δ, o', b, T', hη, hQ, w887682, -, hδ, hH, w158879, w006139⟩ :=
    w190408 S (G g) θ (hS.mono (hG.v269580 g).le) Ω C P o ξ Γ
  subst hδ
  set f := IsScalarTower.toAlgHom S.k C Ω
  have hQf : (S.G.map S.homogeneous f Q).v753664 fun l => f (η l) := S.G.w508735 S.homogeneous f hQ
  have w565943 : S.ω.w402805 o fun l => f (η l) :=
    ⟨hη.1, show f (η o) = 1 by rw [hη.2.1, map_one], fun i => by
      rw [← MvPolynomial.comp_aeval_apply, hη.2.2 i, map_zero]⟩
  have w704184 : ∀ l, w854558 (G^[3] g) (fun t : T => ξ t) (f (η l)) := fun l =>
    w394141 hG hT hbasis Γ (w887682 l)
  obtain ⟨a, w, hw, hfix, w240261⟩ := w252366 hG hT hS hP hbasis Γ
  have w008312 : ∀ l, w854558 (G^[40] (G^[3] g)) w (f (η l)) := fun l =>
    w240261 _ (η l) (hG.w016201 3 g) (w704184 l)
  obtain ⟨n, w143865, hnle, w274705⟩ := w285382 P hw hfix hQf w008312 hH
  have hM : G^[40] (G^[3] g) ≤ G^[43] g := hG.w907279 40 le_rfl
  have hn : n ≤ G' g := by
    refine w974735 (i := 45) (hnle.trans (hG.v435866 (hG.v049081 hM ?_))) (by norm_num)
    exact hr.trans (hG.w016201 43 g)
  have h2g : 2 * g ≤ G^[1] g := by simpa [two_mul] using hG.v707039 (i := 0) le_rfl le_rfl
  have w119071 : 2 * G (G g) ≤ G^[3] g := by
    simpa [two_mul] using hG.v707039 (i := 2) (x := G (G g)) (y := G (G g)) le_rfl le_rfl
  obtain ⟨V₁, hV₁, hτ₁⟩ := w725027 w731079 (hP.mono (by omega : g ≤ 2 * g)) (by omega : 2 * (S.r + 1) ≤ 2 * g)
  have w633919 : g ≤ G (G g) := (hG.v269580 g).le.trans (hG.v269580 (G g)).le
  obtain ⟨V₂, hV₂, hτ₂⟩ := w725027 w731079 (w006139.mono (by omega : G (G g) ≤ 2 * G (G g)))
    (by omega : 2 * (S.r + 1) ≤ 2 * G (G g))
  set V₃ : Finset S.E := Finset.univ.image fun ib : Fin Γ.p × Fin S.ω.g => Γ.lam ib.1 ib.2
  have hp : Γ.p ≤ G g := by have := Γ.card; omega
  have hV₃ : w943134 (G^[2] g) V₃ := by
    refine ⟨Finset.card_image_le.trans ?_, fun t ht => ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.v904578 (i := 1) hp (w695476.trans (hG.w016201 1 g))
    · obtain ⟨⟨i, c⟩, -, rfl⟩ := Finset.mem_image.1 ht
      exact (Γ.w041821 i c).1.mono (hG.w016201 1 (G g))
  have hV : w943134 (G' g) (V₁ ∪ V₂ ∪ V₃) := by
    refine ((hV₁.v005054 hV₂).v005054 hV₃).mono (w974735 (i := 7) ?_ (by norm_num))
    have e1 : G (2 * g) ≤ G^[5] g := hG.up (hG.v073861 h2g) (by norm_num)
    have e2 : G (2 * G (G g)) ≤ G^[5] g := hG.up (hG.v073861 w119071) (by norm_num)
    have w694113 : G^[2] g ≤ G^[5] g := hG.w324033 (by norm_num) le_rfl
    have w824796 := hG.v707039 e1 e2
    have w372194 := hG.v707039 (hG.up w824796 (le_refl 6)) (hG.up w694113 (by norm_num : 5 ≤ 6))
    exact w372194
  have w720652 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ c, Γ.lam i c • S.w911943 D P c = 0) → ∀ l, D (f (η l)) = 0 := by
    intro D hD l
    have hu := (Γ.kernel D).2 hD
    have halg := (Γ.closure (f (η l))).1 ⟨η l, rfl⟩
    exact w671996.w715105 (D.restrictScalars ℚ)
      (S := Set.range fun i => algebraMap C Ω (Γ.u i)) (by rintro _ ⟨i, rfl⟩; exact hu i) halg
  have w930040 : ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V₁ ∪ V₂ ∪ V₃, τ t = t) → ∀ x,
      (x ∈ S.w213036 P ↔ S.v089970 τ x ∈ S.w213036 P) ∧ (x ∈ H ↔ S.v089970 τ x ∈ H) := by
    intro τ hτ x
    refine ⟨hτ₁ τ (fun t ht => hτ t (by simp [ht])) x, ?_⟩
    have h2 := hτ₂ τ (fun t ht => hτ t (by simp [ht])) x
    rwa [hH] at h2
  exact ⟨
    { H := H
      Q := S.G.map S.homogeneous f Q
      η := fun l => f (η l)
      p := Γ.p
      lam := Γ.lam
      n := n
      V := V₁ ∪ V₂ ∪ V₃
      sized := hP.mono (w974735 (i := 0) le_rfl (by norm_num))
      basis := hbasis
      w994966 := ⟨w565943, hQf, fun l => (w704184 l).mono (w974735 le_rfl (by norm_num))⟩
      w535131 := hH
      w736259 := ⟨o', b, T', w006139.mono (w974735 (i := 2) le_rfl (by norm_num))⟩
      le := w158879
      w133838 := w040708 _ hH
      index := ⟨w143865, hn, w274705⟩
      constants := ⟨hV, hp.trans (w974735 (i := 1) le_rfl (by norm_num)), fun i c =>
        Finset.mem_union_right _ (Finset.mem_image.2 ⟨(i, c), Finset.mem_univ _, rfl⟩)⟩
      frame := Γ.constant
      w061424 := w720652
      w295041 := w930040 }⟩

end w387988.w430892
