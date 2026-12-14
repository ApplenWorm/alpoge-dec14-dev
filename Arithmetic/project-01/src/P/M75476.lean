import P.M18148
import P.M44824
import P.M49785
set_option autoImplicit false

noncomputable section

open MvPolynomial w341306 w341306.w959108 Matrix

namespace w675311

namespace w545054

theorem push {E L : Type} [Field E] [Field L] (f : E →+* L) {p m : ℕ} (O : ValuationSubring L) {τ₀ : Fin p → E} {τ : Fin p → L}
    (hτ : ∀ a, f (τ₀ a) = τ a) {π : (Fin m → Fin p) → E} {M' M : Matrix (Fin p) (Fin p) E} (h : M' * M = 1)
    (q : ∀ i (I : Fin m → Fin p), v122109 τ₀ i * w668941 π (fun t => M' (I t)) ∈ O.comap f) :
    M'.map f * (Mᵀ.map f)ᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 (f ∘ π) (fun t => M'.map f (I t)) ∈ O := by
  refine ⟨(Matrix.map_mul (L := M') (M := M) (f := f)).symm.trans (by rw [h, Matrix.map_one _ f.map_zero f.map_one]), fun i I => ?_⟩
  have := ValuationSubring.mem_comap.1 (q i I)
  rw [map_mul, w292640, funext hτ, w668941, map_sum] at this
  simp only [map_mul, map_prod] at this
  exact this

theorem v044035 (o : v119115) (co : w565689) {r n n' d a₀ b₀ p : ℕ} (E L J : Type) [Field E] [Field L] [Algebra w340002 E] [Algebra w340002 L]
    [Algebra E L] [IsScalarTower w340002 E L] [Finite J] (τ : Fin p → L) (F : w572068 r n L) (h : J → GL (Fin n) L) (τ₀ : Fin p → E)
    (F₀ : w572068 r n E) (h₀ : J → GL (Fin n) E) (hτ : ∀ a, algebraMap E L (τ₀ a) = τ a)
    (hF : map (algebraMap E L) F₀ = F) (hh : ∀ j, (h₀ j).val.map (algebraMap E L) = (h j).val)
    (fg : (⊤ : IntermediateField w340002 E).FG) (ha : 0 < a₀) (hb : 0 < b₀) (hp : 0 < p) (w465623 : AlgebraicIndependent w340002 τ)
    (w942729 : w371974 n' d a₀ b₀ F) (w609940 : ∀ (D : Derivation w340002 L L) Y, w814801 D F = w393319 Y F → ∀ a, D (τ a) = 0)
    (gen : ∀ D : Derivation w340002 L L, (∀ a, D (τ a) = 0) → ∀ y : E, D (algebraMap E L y) = 0) :
    ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over w340002 O →
      (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
        (∀ (D : Derivation w340002 L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
          ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O) ∧
      ∀ j, w966096 (n - (n' + 1)) d O (w547636 (h j).val F) → ∃ (α : Fin p → v973332 r n →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
        M' * Mᵀ = 1 ∧ (∀ (D : Derivation w340002 L L) b, ∑ a, M b a * D (τ a) = D ((w547636 (h j).val F).coeff (α b))) ∧
          ∀ i (I : Fin m → Fin p), v122109 τ i * w668941 π (fun t => M' (I t)) ∈ O := by
  have w015032 := o.w643805
  have w582664 := o.w547636
  have inj : Function.Injective (algebraMap E L) := (algebraMap E L).injective
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap w340002 E).injective
  obtain ⟨e⟩ := o.w561891 r n (n - (n' + 1)) d
  obtain ⟨ext, rep⟩ := (w015032 w340002 L).2.2 E
  have kill : ∀ D : Derivation w340002 E E, (∀ a, D (τ₀ a) = 0) → D = 0 := fun D hD => by
    obtain ⟨D', hD'⟩ := ext D
    refine Derivation.ext fun y => inj ?_
    rw [← hD', gen D' (fun a => by rw [← hτ, hD', hD, map_zero]) y, Derivation.zero_apply, map_zero]
  have w725086 : AlgebraicIndependent w340002 τ₀ := AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom w340002 E L) (by
    have : (IsScalarTower.toAlgHom w340002 E L) ∘ τ₀ = τ := funext hτ
    rwa [this])
  have tb : IsTranscendenceBasis w340002 τ₀ := w257994 w725086 fun y => ((w015032 w340002 E).1 _ y).2 fun D hD => by
    rw [kill D fun a => hD _ ⟨a, rfl⟩, Derivation.zero_apply]
  obtain ⟨δ, hδ⟩ := (w015032 w340002 E).2.1 p τ₀ w725086
  have w886740 : w371974 n' d a₀ b₀ F₀ := ((o.w149801 r n n' d a₀ b₀ E F₀).2 L (algebraMap E L)).1 (by rwa [hF])
  have mp := fun P : w572068 r n E => (w582664 r n E P).2.2.2.2.2.1 L (algebraMap E L)
  have down : ∀ (O : ValuationSubring L) (P : w572068 r n E), w294144 d P →
      (∀ α, (map (algebraMap E L) P).coeff α ∈ O) →
      (∃ l, O.valuation (w080660 (map (algebraMap E L) P) (e.φ l)) = 1) → w966096 (n - (n' + 1)) d (O.comap (algebraMap E L)) P := by
    intro O P hP h1 ⟨l, hl⟩
    refine (e.good E _ P hP).2 ⟨fun α => ?_, l, ?_⟩
    · rw [ValuationSubring.mem_comap, ← coeff_map]
      exact h1 α
    · rw [(mp P).2.2.2.1] at hl
      exact w297681 O _ _ hl
  have w733040 : ∀ (D : Derivation w340002 E E) Y, w814801 D F₀ = w393319 Y F₀ → D = 0 := fun D Y hY => by
    obtain ⟨D', hD'⟩ := ext D
    have e1 : w814801 D' F = map (algebraMap E L) (w814801 D F₀) := by
      refine MvPolynomial.ext _ _ fun α => ?_
      rw [((w582664 r n L F).2.2.2.2.2.2.2.2.2 w340002 D').1, coeff_map, ((w582664 r n E F₀).2.2.2.2.2.2.2.2.2 w340002 D).1, ← hF, coeff_map, hD']
    rw [hY, (mp F₀).2.1, hF] at e1
    refine kill D fun a => inj ?_
    rw [← hD', hτ, w609940 D' _ e1 a, map_zero]
  obtain ⟨m, π, hs, H⟩ := co r n n' d a₀ b₀ p E τ₀ δ F₀ ha hb ⟨fg, tb, hδ⟩ w886740 w733040 J h₀ hp
  refine ⟨m, algebraMap E L ∘ π, fun z => hs (funext fun I => (map_eq_zero _).1 (congrFun z I)), fun O hO => ?_⟩
  have w474133 : Over w340002 (O.comap (algebraMap E L)) := fun a => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO a
  obtain ⟨⟨z, M', w617143, w020316⟩, H2⟩ := H _ w474133
  refine ⟨⟨fun b => algebraMap E L (z b), _, _, (push _ O hτ w617143 w020316).1, fun D b => ?_, (push _ O hτ w617143 w020316).2⟩, fun j hj => ?_⟩
  · rw [rep p τ₀ δ tb hδ D (z b), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, map_div₀, hτ]
    ring
  · have e2 : map (algebraMap E L) (w547636 (h₀ j).val F₀) = w547636 (h j).val F := by rw [(mp F₀).1, hh, hF]
    have g1 := (e.good L O _ (((w582664 r n L F).2.2.2.1 d w942729.w248965).1 (h j).val)).1 hj
    rw [← e2] at g1
    obtain ⟨α, M', w617143, w020316⟩ := H2 j (down O _ (((w582664 r n E F₀).2.2.2.1 d w886740.w248965).1 (h₀ j).val) g1.1 g1.2)
    refine ⟨α, _, _, (push _ O hτ w617143 w020316).1, fun D b => ?_, (push _ O hτ w617143 w020316).2⟩
    rw [← e2, coeff_map, rep p τ₀ δ tb hδ D]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, hτ]

end w545054

theorem w432072 : v119115 → w565689 → w365001 := by
  intro o co r n n' d a₀ b₀ p L J _ _ _ _ τ F h ha hb hp w465623 w942729 w609940 gen
  obtain ⟨_⟩ := w545054.v602423 L
  obtain ⟨E, τ₀, F₀, h₀, hτ, hF, hh, fg, kill⟩ := w814132.w693740 (k := w340002) τ F h
  obtain ⟨m, π, w837908, H⟩ := w545054.v044035 o co E L J τ F h τ₀ F₀ h₀ hτ hF hh fg ha hb hp (w545054.v777704 w340002 w465623) w942729
    (fun D Y e a => by
      obtain ⟨D', q⟩ := w545054.v105279 w340002 D
      exact (q _).symm.trans (w609940 D' Y (Eq.trans (by simp only [w814801, q]) e) a)) fun D hD y => by
      obtain ⟨D', q⟩ := w545054.v105279 w340002 D
      obtain ⟨g1, g2⟩ := gen D' fun a => (q _).trans (hD a)
      refine kill D hD (fun α => ?_) (fun j i i' => (q _).symm.trans (g2 j i i')) y
      rw [← q, ← ((o.w547636 r n L F).2.2.2.2.2.2.2.2.2 ℚ D').1, g1]
      simp
  refine ⟨m, π, w837908, fun O hO => ?_⟩
  obtain ⟨⟨z, M, M', w617143, w020316, w209388⟩, H2⟩ := H O (w545054.w700363 w340002 hO)
  refine ⟨⟨z, M, M', w617143, fun D b => ?_, w209388⟩, fun j hj => ?_⟩
  · obtain ⟨D', q⟩ := w545054.up w340002 o.w643805 D
    simpa only [q] using w020316 D' b
  · obtain ⟨α, M, M', w617143, w020316, w209388⟩ := H2 j hj
    refine ⟨α, M, M', w617143, fun D b => ?_, w209388⟩
    obtain ⟨D', q⟩ := w545054.up w340002 o.w643805 D
    simpa only [q] using w020316 D' b

end w675311
