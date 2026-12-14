module

public import P.M45971
public import P.M12605
public import P.M70893

@[expose] public section


noncomputable section
open scoped BigOperators
namespace w883580.Field
open w357961 w357961.w080701

namespace w004462

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

def w180815 (h n : ι → ℕ) (V₀ : w131897 → ∀ α, w778835 D (h α ^ 2)) (Y₀ : w131897 → ∀ α, w778835 D (n α)) :
    w131897 → ∀ α, w778835 D (n α * h α ^ 2) :=
  fun ω α j => (((V₀ ω α j).val * n α + (Y₀ ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

def w205727 (h n : ι → ℕ) (H : w131897 → ∀ α, w778835 D (h α)) (L : w131897 → ∀ α, w778835 D (n α))
    (Y₀ : w131897 → ∀ α, w778835 D (n α)) : w131897 → ∀ α, w778835 D (h α * n α) :=
  fun ω α j => (((H ω α j).val * n α + (L ω α j).val : ℕ) : ZMod (h α * n α)) -
    (((Y₀ ω α j).val : ℕ) : ZMod (h α * n α))

def w708559 (b : Module.Basis D ℤ O) (q w166199 h n : ι → ℕ) (π : ι → O) (X : w131897 → ∀ α, w778835 D (q α))
    (U : w131897 → ∀ α, w778835 D (w166199 α)) (w249891 : w131897 → ∀ α, w778835 D (n α * h α ^ 2)) : w131897 → ∀ α, w778835 D (q α) :=
  fun ω α => X ω α + w909024 b (q α) (π α * w136914 b (w249891 ω α)) - w909024 b (q α) (w136914 b (U ω α))

def w008047 (b : Module.Basis D ℤ O) (q w166199 h n : ι → ℕ) (π : ι → O) (Z : w131897 → ∀ α, w778835 D (q α))
    (U : w131897 → ∀ α, w778835 D (w166199 α)) (V₀ : w131897 → ∀ α, w778835 D (h α ^ 2)) : w131897 → ∀ α, w778835 D (q α) :=
  fun ω α => Z ω α + w909024 b (q α) (w136914 b (U ω α)) - w909024 b (q α) (π α * (n α • w136914 b (V₀ ω α)))

def w359468 (h n : ι → ℕ) (w249891 : w131897 → ∀ α, w778835 D (n α * h α ^ 2)) (W : w131897 → ∀ α, w778835 D (h α * n α)) :
    w131897 → ∀ α, w778835 D (n α * h α ^ 2) :=
  fun ω α j => w249891 ω α j + (((W ω α j).val : ℕ) : ZMod (n α * h α ^ 2))

theorem w758119 (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : w131897 → ∀ α, w778835 D (h α ^ 2)) (Y₀ : w131897 → ∀ α, w778835 D (n α)) (ω : w131897) (α : ι) (j : D) :
    (w180815 h n V₀ Y₀ ω α j).val = (V₀ ω α j).val * n α + (Y₀ ω α j).val := by
  unfold w180815
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
  have h1 := ZMod.val_lt (V₀ ω α j)
  have h2 := ZMod.val_lt (Y₀ ω α j)
  have h3 : (V₀ ω α j).val + 1 ≤ h α ^ 2 := h1
  calc (V₀ ω α j).val * n α + (Y₀ ω α j).val < (V₀ ω α j).val * n α + n α := by omega
    _ = ((V₀ ω α j).val + 1) * n α := by ring
    _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
    _ = n α * h α ^ 2 := by ring

theorem w901727 (b : Module.Basis D ℤ O) (h n : ι → ℕ) [∀ α, NeZero (h α)] [∀ α, NeZero (n α)]
    (V₀ : w131897 → ∀ α, w778835 D (h α ^ 2)) (Y₀ : w131897 → ∀ α, w778835 D (n α)) (ω : w131897) (α : ι) :
    w136914 b (w180815 h n V₀ Y₀ ω α) = n α • w136914 b (V₀ ω α) + w136914 b (Y₀ ω α) := by
  unfold w136914
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [w758119]
  push_cast
  rw [add_smul, mul_comm, mul_smul, natCast_zsmul]

theorem w575385 (b : Module.Basis D ℤ O) (q : ℕ) (s t : O) : w909024 b q (s + t) = w909024 b q s + w909024 b q t := by
  funext j
  simp [w909024, map_add]

def w833169 (h n : ι → ℕ) {w166199 : ι → ℕ}
    (p : ((∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (h α ^ 2)) × (∀ α, w778835 D (h α)) × (∀ α, w778835 D (n α))) ×
      (∀ α, w778835 D (n α))) :
    (∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (n α * h α ^ 2)) × (∀ α, w778835 D (h α * n α)) :=
  (p.1.1, fun α j => (((p.1.2.1 α j).val * n α + (p.2 α j).val : ℕ) : ZMod (n α * h α ^ 2)),
    fun α j => (((p.1.2.2.1 α j).val * n α + (p.1.2.2.2 α j).val : ℕ) : ZMod (h α * n α)) -
      (((p.2 α j).val : ℕ) : ZMod (h α * n α)))

theorem w642535 (h n : ι → ℕ) (w166199 : ι → ℕ) [∀ α, NeZero (w166199 α)] [∀ α, NeZero (h α)]
    [∀ α, NeZero (n α)] : Function.Bijective (w833169 (D := D) h n (w166199 := w166199)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨u, v, hh, l⟩, y⟩ ⟨⟨u', v', hh', l'⟩, y'⟩ heq
    simp only [w833169, Prod.mk.injEq] at heq
    obtain ⟨hu, hyv, hw⟩ := heq
    have key : ∀ α j, v α j = v' α j ∧ y α j = y' α j := by
      intro α j
      have e := congrArg ZMod.val (congrFun (congrFun hyv α) j)
      have w583709 := ZMod.val_lt (y α j)
      have w493100 := ZMod.val_lt (y' α j)
      have lt : ∀ (a : ZMod (h α ^ 2)) (c : ZMod (n α)), a.val * n α + c.val < n α * h α ^ 2 := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α ^ 2 := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α ^ 2 * n α := Nat.mul_le_mul_right _ h3
          _ = n α * h α ^ 2 := by ring
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have w445233 : (y α j).val = (y' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w583709,
          Nat.mod_eq_of_lt w493100] using this
      have ev : (v α j).val = (v' α j).val := by
        rw [w445233] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ ev, ZMod.val_injective _ w445233⟩
    have w573381 : v = v' := funext fun α => funext fun j => (key α j).1
    have hy : y = y' := funext fun α => funext fun j => (key α j).2
    subst w573381 hy
    have w362322 : ∀ α j, hh α j = hh' α j ∧ l α j = l' α j := by
      intro α j
      have e0 := congrFun (congrFun hw α) j
      have e := congrArg ZMod.val (sub_left_injective e0)
      have lt : ∀ (a : ZMod (h α)) (c : ZMod (n α)), a.val * n α + c.val < h α * n α := by
        intro a c
        have := ZMod.val_lt a
        have := ZMod.val_lt c
        have h3 : a.val + 1 ≤ h α := by omega
        calc a.val * n α + c.val < a.val * n α + n α := by omega
          _ = (a.val + 1) * n α := by ring
          _ ≤ h α * n α := Nat.mul_le_mul_right _ h3
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _ _), Nat.mod_eq_of_lt (lt _ _)] at e
      have hD : 0 < n α := Nat.pos_of_ne_zero (NeZero.ne _)
      have w583709 := ZMod.val_lt (l α j)
      have w493100 := ZMod.val_lt (l' α j)
      have el : (l α j).val = (l' α j).val := by
        have := congrArg (· % n α) e
        simpa only [Nat.mul_add_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt w583709,
          Nat.mod_eq_of_lt w493100] using this
      have w766643 : (hh α j).val = (hh' α j).val := by
        rw [el] at e
        exact Nat.eq_of_mul_eq_mul_right hD (Nat.add_right_cancel e)
      exact ⟨ZMod.val_injective _ w766643, ZMod.val_injective _ el⟩
    have w004599 : hh = hh' := funext fun α => funext fun j => (w362322 α j).1
    have w667311 : l = l' := funext fun α => funext fun j => (w362322 α j).2
    subst hu w004599 w667311
    rfl
  · simp only [w778835, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
      mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
    ring

end w004462

open w004462 in
theorem w208763 {ι : Type} [Fintype ι] [DecidableEq ι] {O : Type} [CommRing O] {D : Type} [Fintype D]
    [DecidableEq D] (b : Module.Basis D ℤ O) (q w166199 h n : ι → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (w166199 α)]
    [∀ α, NeZero (h α)] [∀ α, NeZero (n α)] {Γ : ι → Type} [∀ α, Fintype (Γ α)] [∀ α, Nonempty (Γ α)]
    (π : ι → O) (X : w131897 → ∀ α, w778835 D (q α)) (Rx : w131897 → ∀ α, Γ α) (U : w131897 → ∀ α, w778835 D (w166199 α))
    (V₀ : w131897 → ∀ α, w778835 D (h α ^ 2)) (H : w131897 → ∀ α, w778835 D (h α)) (L : w131897 → ∀ α, w778835 D (n α))
    (hU : w369767 (v908891 (v908891 X Rx) (v908891 U (v908891 V₀ (v908891 H L))))) :
    ∃ Y₀ : w131897 → ∀ α, w778835 D (n α),
      w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)) ∧
      w369767 (v908891 (w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀)) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)) ∧
      w369767 (v908891 (w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀))
        (v908891 U (v908891 (w180815 h n V₀ Y₀) (w205727 h n H L Y₀)))) ∧
      w704569 U (v908891 U (v908891 V₀ (v908891 H L))) ∧
      w704569 (w180815 h n V₀ Y₀) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) ∧
      w704569 (w205727 h n H L Y₀) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) ∧
      (∀ ω α, X ω α = w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀) ω α + w909024 b (q α) (w136914 b (U ω α)) -
        w909024 b (q α) (π α * w136914 b (w180815 h n V₀ Y₀ ω α))) ∧
      (∀ ω α, X ω α = w008047 b q w166199 h n π (w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀)) U V₀ ω α -
        w909024 b (q α) (π α * w136914 b (Y₀ ω α))) ∧
      w369767 (v908891 (fun ω α => ((w008047 b q w166199 h n π (w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀)) U V₀ ω α,
        Y₀ ω α), Rx ω α)) (v908891 U (v908891 V₀ (v908891 H L)))) ∧
      ∃ σ : w328301, w205776 σ (w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀)) =
          w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀) ∧
        w205776 σ U = U ∧ w205776 σ (w205727 h n H L Y₀) = w205727 h n H L Y₀ ∧
        w205776 σ (w180815 h n V₀ Y₀) = w359468 h n (w180815 h n V₀ Y₀) (w205727 h n H L Y₀) := by
  classical
  obtain ⟨Y₀, w896554, w489762⟩ := w264918 (∀ α, w778835 D (n α)) hU.1
  have w590955 : w369767 (v908891 (v908891 (v908891 X Rx) (v908891 U (v908891 V₀ (v908891 H L)))) Y₀) :=
    w250976.2 ⟨hU, w896554, w489762.symm⟩
  have c1 : w369767 (v908891 (v908891 X Rx) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)) :=
    w063112.w523873 w590955 (Equiv.prodAssoc _ _ _)
  have w306810 : w369767 (v908891 X (v908891 Rx (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀))) :=
    w063112.w523873 c1 (Equiv.prodAssoc _ _ _)
  obtain ⟨hX, w609474, w386619⟩ := w250976.1 w306810
  obtain ⟨w593010, w937673, -⟩ := w250976.1 w609474
  let e : ((∀ α, Γ α) × (((∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (h α ^ 2)) × (∀ α, w778835 D (h α)) ×
      (∀ α, w778835 D (n α))) × (∀ α, w778835 D (n α)))) → ((∀ α, w778835 D (q α)) ≃ (∀ α, w778835 D (q α))) := fun p =>
    Equiv.addRight (fun α => w909024 b (q α) (π α * w136914 b (fun j =>
      ((((p.2.1.2.1 α j).val * n α + (p.2.2 α j).val : ℕ) : ZMod (n α * h α ^ 2))))) -
      w909024 b (q α) (w136914 b (p.2.1.1 α)))
  obtain ⟨w336062, w222497⟩ := Indep.w381272 hX w386619 e
  have w025614 : (fun ω => e (v908891 Rx (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) ω) (X ω)) =
      w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀) := by
    funext ω α
    simp only [e, Equiv.coe_addRight, Pi.add_apply, w708559, w180815]
    exact (add_sub_assoc _ _ _).symm
  rw [w025614] at w336062 w222497
  set w182391 := w708559 b q w166199 h n π X U (w180815 h n V₀ Y₀) with w272961
  have c2 : w369767 (v908891 w182391 (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)) :=
    w250976.2 ⟨w336062, w937673, w222497.mono (w063112.w656511 _) (w063112.w240671 _ _)⟩
  have w141788 : w369767 (v908891 U (v908891 (w180815 h n V₀ Y₀) (w205727 h n H L Y₀))) :=
    w063112.w523873 w937673 (Equiv.ofBijective _ (w642535 (D := D) h n w166199))
  have w917157 : w704569 (v908891 U (v908891 (w180815 h n V₀ Y₀) (w205727 h n H L Y₀)))
      (v908891 Rx (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀)) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨-, ⟨hu, w573381, hh, hl⟩, hy⟩ := hω
    show (U ω, w180815 h n V₀ Y₀ ω, w205727 h n H L Y₀ ω) = (U ω', w180815 h n V₀ Y₀ ω', w205727 h n H L Y₀ ω')
    unfold w180815 w205727
    rw [hu, w573381, hh, hl, hy]
  have w915672 : w369767 (v908891 w182391 (v908891 U (v908891 (w180815 h n V₀ Y₀) (w205727 h n H L Y₀)))) :=
    w250976.2 ⟨w336062, w141788, w222497.mono (w063112.w656511 _) w917157⟩
  have f1 : w704569 U (v908891 U (v908891 V₀ (v908891 H L))) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    exact hω.1
  have f2 : w704569 (w180815 h n V₀ Y₀) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, w573381, -, -⟩, hy⟩ := hω
    show w180815 h n V₀ Y₀ ω = w180815 h n V₀ Y₀ ω'
    unfold w180815
    rw [w573381, hy]
  have w207706 : w704569 (w205727 h n H L Y₀) (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) := by
    intro ω ω' hω
    simp only [Prod.mk.injEq] at hω
    obtain ⟨⟨-, -, hh, hl⟩, hy⟩ := hω
    show w205727 h n H L Y₀ ω = w205727 h n H L Y₀ ω'
    unfold w205727
    rw [hh, hl, hy]
  have w674330 : ∀ ω α, X ω α = w182391 ω α + w909024 b (q α) (w136914 b (U ω α)) -
      w909024 b (q α) (π α * w136914 b (w180815 h n V₀ Y₀ ω α)) := by
    intro ω α
    simp only [w272961, w708559]
    abel
  have w399631 : ∀ ω α, X ω α = w008047 b q w166199 h n π w182391 U V₀ ω α - w909024 b (q α) (π α * w136914 b (Y₀ ω α)) := by
    intro ω α
    simp only [w272961, w008047, w708559]
    rw [w901727, mul_add, w575385]
    abel
  let e2 : ((∀ α, Γ α) × (((∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (h α ^ 2)) × (∀ α, w778835 D (h α)) ×
      (∀ α, w778835 D (n α))) × (∀ α, w778835 D (n α)))) → ((∀ α, w778835 D (q α)) ≃ (∀ α, w778835 D (q α))) := fun p =>
    Equiv.addRight (fun α => w909024 b (q α) (π α * w136914 b (p.2.2 α)))
  obtain ⟨w775407, w837942⟩ := Indep.w381272 hX w386619 e2
  have w763757 : (fun ω => e2 (v908891 Rx (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀) ω) (X ω)) =
      w008047 b q w166199 h n π w182391 U V₀ := by
    funext ω α
    simp only [e2, Equiv.coe_addRight, Pi.add_apply]
    rw [w399631 ω α]
    exact sub_add_cancel _ _
  rw [w763757] at w775407 w837942
  have w013442 : w369767 (v908891 (w008047 b q w166199 h n π w182391 U V₀) (v908891 Rx (v908891 (v908891 U (v908891 V₀ (v908891 H L))) Y₀))) :=
    w250976.2 ⟨w775407, w609474, w837942⟩
  let w694113 : ((∀ α, w778835 D (q α)) × (∀ α, Γ α) × (((∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (h α ^ 2)) ×
      (∀ α, w778835 D (h α)) × (∀ α, w778835 D (n α))) × (∀ α, w778835 D (n α)))) ≃
      ((∀ α, (w778835 D (q α) × w778835 D (n α)) × Γ α) × ((∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (h α ^ 2)) ×
      (∀ α, w778835 D (h α)) × (∀ α, w778835 D (n α)))) :=
    { toFun := fun p => (fun α => ((p.1 α, p.2.2.2 α), p.2.1 α), p.2.2.1)
      invFun := fun p => (fun α => (p.1 α).1.1, fun α => (p.1 α).2, p.2, fun α => (p.1 α).1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have w858088 := w063112.w523873 w013442 w694113
  have hF : w369767 (v908891 w182391 (v908891 U (v908891 (w205727 h n H L Y₀) (w180815 h n V₀ Y₀)))) :=
    w063112.w523873 w915672 (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodComm _ _)))
  let φ : ((∀ α, w778835 D (q α)) × (∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (h α * n α)) ×
      (∀ α, w778835 D (n α * h α ^ 2))) ≃
      ((∀ α, w778835 D (q α)) × (∀ α, w778835 D (w166199 α)) × (∀ α, w778835 D (h α * n α)) ×
      (∀ α, w778835 D (n α * h α ^ 2))) :=
    { toFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      invFun := fun p => (p.1, p.2.1, p.2.2.1,
        fun α j => p.2.2.2 α j - (((p.2.2.1 α j).val : ℕ) : ZMod (n α * h α ^ 2)))
      left_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp
      right_inv := fun p => by obtain ⟨a, b, c, d⟩ := p; simp }
  have hF' : w369767 (v908891 w182391 (v908891 U (v908891 (w205727 h n H L Y₀)
      (w359468 h n (w180815 h n V₀ Y₀) (w205727 h n H L Y₀))))) :=
    w063112.w523873 hF φ
  obtain ⟨g, hg⟩ := conj' hF.1 hF'.1 (w063112.w664926 hF hF')
  refine ⟨Y₀, c1, c2, w915672, f1, f2, w207706, w674330, w399631, w858088, g, ?_, ?_, ?_, ?_⟩
  · funext ω
    exact congrArg Prod.fst (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.1) (congrFun hg ω)
  · funext ω
    exact congrArg (fun p => p.2.2.2) (congrFun hg ω)

end w883580.Field
