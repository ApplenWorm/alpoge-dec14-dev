module
public import P.M82260
public import P.M24196
public import P.M56520

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w785084
variable (S : w192698) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem w389123 (D : Derivation S.E L L) {P : S.G.v294081 L} {o x} (h : P.v753664 x) (ho : S.ω.w402805 o x)
    (a : Fin S.ω.g) : S.w911943 D P a = S.ω.v080867 a o x D :=
  w473788.w606158.w326862 S.G S.homogeneous a _ h ho

theorem w866150 (D D' : Derivation S.E L L) (P : S.G.v294081 L) (a : Fin S.ω.g) :
    S.w911943 (D + D') P a = S.w911943 D P a + S.w911943 D' P a := by
  obtain ⟨o, x, ho, hx⟩ := w473788.v294081.w940428 S.homogeneous P
  simp only [w389123 S _ hx ho, w473788.v080867, Derivation.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem w904248 (f : L) (D : Derivation S.E L L) (P : S.G.v294081 L) (a : Fin S.ω.g) :
    S.w911943 (f • D) P a = f * S.w911943 D P a := by
  obtain ⟨o, x, ho, hx⟩ := w473788.v294081.w940428 S.homogeneous P
  simp only [w389123 S _ hx ho, w473788.v080867, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem w341473 (t u : Derivation S.E L L) (P : S.G.v294081 L) (a : Fin S.ω.g) :
    t (S.w911943 u P a) - u (S.w911943 t P a) = S.w911943 ⁅t, u⁆ P a := by
  obtain ⟨o, x, ho, hx⟩ := w473788.v294081.w940428 S.homogeneous P
  have hb : (⇑(⁅t.restrictScalars S.k, u.restrictScalars S.k⁆ : Derivation S.k L L)) =
      ⇑(⁅t, u⁆ : Derivation S.E L L) := by
    funext y
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have h := S.closed L o x ho a (t.restrictScalars S.k) (u.restrictScalars S.k)
  rw [hb] at h
  rw [w389123 S _ hx ho, w389123 S _ hx ho, w389123 S _ hx ho]
  exact h

def w401224 (n p : ℕ) (η : Fin n → S.G.v294081 L) (lam : Fin p → Fin S.ω.g → S.E) :
    Derivation S.E L L →ₗ[L] (Fin (n * p) → L) where
  toFun D i := ∑ a, lam (finProdFinEquiv.symm i).2 a • S.w911943 D (η (finProdFinEquiv.symm i).1) a
  map_add' D D' := by
    funext i
    simp only [w866150, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' f D := by
    funext i
    simp only [w904248, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem w079912 (n p : ℕ) (η : Fin n → S.G.v294081 L) (lam : Fin p → Fin S.ω.g → S.E)
    (t u : Derivation S.E L L) (i : Fin (n * p)) :
    t (w401224 S n p η lam u i) - u (w401224 S n p η lam t i) = w401224 S n p η lam ⁅t, u⁆ i := by
  simp only [w401224, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, w341473]

theorem w071621 (n p : ℕ) (η : Fin n → S.G.v294081 L) (lam : Fin p → Fin S.ω.g → S.E)
    (C : IntermediateField S.E L) (s : L) (μ : Fin (n * p) → C)
    (hs : ∀ v : Derivation C L L, v s = ∑ i, μ i • w401224 S n p η lam (v.restrictScalars S.E) i)
    (v : Derivation C L L) : v s = 0 := by
  classical
  haveI : IsScalarTower S.k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose o x hx w347252 using fun j => w473788.v294081.w940428 S.homogeneous (η j)
  refine w738118 S.homogeneous S.ω (E := C) o x hx s
    (fun j a => ∑ b, μ (finProdFinEquiv (j, b)) * algebraMap S.E C (lam b a)) (fun v' => ?_) v
  rw [hs v']
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w401224, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    w389123 S _ (w347252 j) (hx j), Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S.E C L, map_mul]
  rw [mul_assoc]
  rfl

end w785084

theorem w417182 : w785084 := by
  intro S L _ _ _ _ n p η lam w
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨Y, w722820, w594193⟩ := w785084.w019569 (w785084.w401224 S n p η lam)
    (w785084.w079912 S n p η lam) (w785084.w071621 S n p η lam)
  have hT : ∀ D i, w785084.w401224 S n p η lam D i = w D (finProdFinEquiv.symm i) := fun _ _ => rfl
  refine ⟨Y, fun s hs => w722820 s fun D => ?_, fun μ hμ => ?_⟩
  · obtain ⟨D', hD'⟩ := hs D
    exact ⟨D', funext fun i => by rw [hT, hT]; exact congrFun hD' _⟩
  · obtain ⟨N, t, y, halg, hrep⟩ := w594193 (fun i => μ (finProdFinEquiv.symm i)) fun v' ⟨D, hD⟩ => by
      have w573381 : w D = fun w828903 => algebraMap S.E L (v' (finProdFinEquiv w828903)) := funext fun w828903 => by
        have := congrFun hD (finProdFinEquiv w828903)
        rw [hT, Equiv.symm_apply_apply] at this
        exact this
      have h := hμ _ ⟨D, w573381⟩
      rw [← h]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by simp only [Equiv.apply_symm_apply]
    refine ⟨N, t, y, halg, fun D => ?_⟩
    rw [← hrep D]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun w828903 => by simp only [hT, Equiv.symm_apply_apply]

end w387988.w430892
