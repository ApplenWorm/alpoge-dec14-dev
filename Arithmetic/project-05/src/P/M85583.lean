module
public import P.M60378
public import P.M81526

@[expose] public section

noncomputable section
namespace w387988.w430892.w047818
open MvPolynomial

variable (S : w192698) {K K₀ : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

def w255565 (Y : S.G.v294081 K) (D : Derivation S.E K₀ K₀) (δ : S.G.v294081 K₀) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D', S.w911943 D' Y = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∑ a, lam a • S.w911943 D δ a = 0


theorem w544417 {Y : S.G.v294081 K} {δ : S.G.v294081 K₀} : S.w788159 Y δ ↔ ∀ D, w255565 S Y D δ :=
  ⟨fun h D lam w605702 => h lam w605702 D, fun h lam w605702 D => h D lam w605702⟩

theorem w866150 (D : Derivation S.E K₀ K₀) (A B : S.G.v294081 K₀) :
    S.w911943 D (A + B) = S.w911943 D A + S.w911943 D B := by
  funext a
  simp only [w192698.w911943, map_add, Pi.add_apply]

theorem w034895 (D : Derivation S.E K₀ K₀) (A : S.G.v294081 K₀) : S.w911943 D (-A) = -S.w911943 D A := by
  funext a
  simp only [w192698.w911943, map_neg, Pi.neg_apply]

namespace w255565
variable {S} {Y : S.G.v294081 K} {D : Derivation S.E K₀ K₀}

theorem add {A B : S.G.v294081 K₀} (hA : w255565 S Y D A) (hB : w255565 S Y D B) : w255565 S Y D (A + B) := by
  intro lam w605702
  rw [w866150]
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hA lam w605702, hB lam w605702, add_zero]

theorem v480196 {A : S.G.v294081 K₀} (hA : w255565 S Y D A) : w255565 S Y D (-A) := by
  intro lam w605702
  rw [w034895]
  simp only [Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, hA lam w605702, neg_zero]

theorem v121055 {A B : S.G.v294081 K₀} (hA : w255565 S Y D A) (hB : w255565 S Y D B) : w255565 S Y D (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.v480196

theorem const (c : S.G.v294081 S.E) : w255565 S Y D (S.const K₀ c) := by
  intro lam _
  simp [S.w775851]

end w255565

theorem w114309 {Y : S.G.v294081 K} {δ : S.G.v294081 K₀} (h : S.w788159 Y δ) (f : K₀ ≃ₐ[S.E] K₀) :
    S.w788159 Y (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) := by
  rw [w544417] at h ⊢
  intro D lam w605702
  have w573381 : ∀ a, S.w911943 D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a =
      f (S.w911943 (w458448.w798836 f D) δ a) := fun a => by
    simp only [w192698.w911943]
    refine S.G.w096168 S.homogeneous _ a _ _ (fun t => ?_) δ
    simp [w458448.w694425]
  have h0 := h (w458448.w798836 f D) lam w605702
  calc ∑ a, lam a • S.w911943 D (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) δ) a
      = f (∑ a, lam a • S.w911943 (w458448.w798836 f D) δ a) := by
        simp only [w573381, map_sum, map_smul]
    _ = 0 := by rw [h0, map_zero]

theorem v562507 (f : K₀ ≃ₐ[S.E] K₀) (c : S.G.v294081 S.E) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (S.const K₀ c) = S.const K₀ c := by
  simp only [w192698.const]
  rw [w473788.w606158.v708928]
  have h : ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K₀) =
      IsScalarTower.toAlgHom S.k S.E K₀ := AlgHom.ext fun t => f.commutes t
  rw [h]

theorem w767807 (f g : K₀ ≃ₐ[S.E] K₀) (P : S.G.v294081 K₀) :
    S.G.map S.homogeneous (((f.trans g : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P =
      S.G.map S.homogeneous ((g : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
        (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) := by
  rw [w473788.w606158.v708928]
  rfl

theorem v738331 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.v294081 K₀) :
    S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  rw [w473788.w606158.v708928]
  exact w473788.v294081.v753664.ext (S.G.w508735 S.homogeneous _ (w473788.v294081.w627354 P)) (by simpa using w473788.v294081.w627354 P)

theorem w940604 (f : K₀ ≃ₐ[S.E] K₀) (P : S.G.v294081 K₀) :
    S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k)
      (S.G.map S.homogeneous ((f.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) P) = P := by
  simpa using v738331 S f.symm P

end w387988.w430892.w047818
