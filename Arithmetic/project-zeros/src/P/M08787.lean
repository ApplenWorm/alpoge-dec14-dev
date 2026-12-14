module

public import P.M71440
public import P.M37508
public import P.M23067
public import P.M00916
public import P.M90552

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w878660

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.Filter w920300.v173046 w920300.v599355

variable {w : w883580.w178017}

def w554424 (σ₀ : Type) (N r : ℕ) : (σ₀ × Fin N) × Fin (r + 1) ≃ (σ₀ × Fin (r + 1)) × Fin N where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def w367021 {σ σ' : Type} (d : σ' ≃ σ) (q : ℕ) : (Box fun _ : σ' => q) ≃ (Box fun _ : σ => q) :=
  Equiv.piCongrLeft' (fun _ : σ' => ZMod q) d

theorem w650098 {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' ≃ Γ) (X : w131897 → Γ') :
    w851296 w.A.tow058570 (fun o => f (X o)) = w851296 w.A.tow058570 X := by
  have hk : Setoid.ker (fun o => f (X o)) = Setoid.ker X :=
    Setoid.ext fun a b => by
      show f (X a) = f (X b) ↔ X a = X b
      exact f.injective.eq_iff
  unfold w851296
  rw [hk]

theorem w155350 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {act' : Γ' → Δ' → Γ'} (f : Γ' ≃ Γ) (g : Δ' ≃ Δ)
    (hc : ∀ a d, f (act' a d) = act (f a) (g d)) {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) :
    Le act' (v663963 f (v477383.w546029 f) ξ) (v663963 g (v477383.w546029 g) y) δ := by
  refine ⟨fun d => ?_, fun A X w611673 => ?_⟩
  · have hb := h.1 (g d)
    have heq : (fun a => act' a d) = f.symm ∘ (fun b => act b (g d)) ∘ f := by
      funext a
      simp only [Function.comp_apply, ← hc, Equiv.symm_apply_apply]
    rw [heq]
    exact f.symm.bijective.comp (hb.comp f.bijective)
  · have hU : w369767 (fun o => (f (A o), g (X o))) := by
      have := w723595 (v477383.w546029 (f.prodCongr g)) _ w611673
      simpa using this
    have h2 := h.2 (fun o => f (A o)) (fun o => g (X o)) hU
    show dist (ξ.Y (fun o => f (A o)) ⊞₂ y.Y (fun o => g (X o)))
      (ξ.Y (fun o => f (act' (A o) (X o))) ⊞₂ y.Y (fun o => g (X o))) ≤ δ
    simp only [hc]
    exact h2

theorem w445284 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ w005195 : w889322 w Γ}
    {y : w889322 w Δ} {δ : ℝ} (hξ : ∀ A : w131897 → Γ, w369767 A → ξ.Y A = w005195.Y A) (h : Le act ξ y δ) :
    Le act w005195 y δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have hA : w369767 A := w723595 w668252 _ w611673
  have hA' : w369767 (fun o => act (A o) (X o)) := w723595 (v173046.w867670.w795291 h.1) _ w611673
  rw [← hξ A hA, ← hξ _ hA']
  exact h.2 A X w611673

theorem w073360 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : w889322 w Γ}
    {y y' : w889322 w Δ} {δ : ℝ} (hy : ∀ X : w131897 → Δ, w369767 X → y.Y X = y'.Y X) (h : Le act ξ y δ) :
    Le act ξ y' δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have hX : w369767 X := w723595 w650351 _ w611673
  rw [← hy X hX]
  exact h.2 A X w611673

theorem w032752 {σ : Type} {sc : w816080} {h η : ℝ} {a : σ → w189047} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (J : w.w514595 sc Q ((a t').w321324 h η)) :
    (cast (congrArg (fun u => w.w514595 sc Q ((a u).w321324 h η)) ht) J).tow223076.tow889322 = J.tow223076.tow889322 := by
  subst ht
  rfl

theorem w849030 {σ : Type} {sc : w816080} {h η : ℝ} {a : σ → w189047} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : w551197 w sc Q ((a t').w321324 h η)) :
    (cast (congrArg (fun u => w551197 w sc Q ((a u).w321324 h η)) ht) ζ).tow889322 = ζ.tow889322 := by
  subst ht
  rfl

theorem w904527 {σ : Type} {sc : w816080} {h η : ℝ} {a : σ → w189047} {Q : ℕ} [NeZero Q] {t t' : σ}
    (ht : t' = t) (ζ : w551197 w sc Q ((a t').w321324 h η)) (hζ : w648824.w464626 ζ) :
    w648824.w464626 (cast (congrArg (fun u => w551197 w sc Q ((a u).w321324 h η)) ht) ζ) := by
  subst ht
  exact hζ

theorem w610990 {sc : w816080} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] {q q₁ : ℕ} [NeZero q] [NeZero q₁] {a b : σ → w189047} {θ c : ℝ≥0}
    {D R o ν e lo U δ δ₁ w943200 w801927 em : ℝ} (d : σ' ≃ σ)
    (s : w682268 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ w943200 w801927 em) :
    Nonempty (w682268 w sc h η σ' q q₁ (fun α => a (d α)) (fun α => b (d α)) θ c D R o ν e lo U δ δ₁ w943200 w801927
      em) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr d]
  have hb : v527728 (w367021 d q) := v477383.w546029 _
  refine ⟨⟨v663963 (w367021 d q) hb s.y, w272972 hb s.rat, ?_, ?_, ?_, ?_, w892367 hb s.mod⟩⟩
  · have h0 : 0 ≤ w117493 s.y := by
      unfold w117493
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold w117493
    split_ifs with hx
    · exact (w865476 s.y _ (w723595 hb _ hx.choose_spec)).symm.le.trans s.w847700
    · exact h0.trans s.w847700
  · obtain ⟨ζ, hG, hN⟩ := s.w305471
    refine ⟨fun α => ζ (d α), fun α => hG (d α), fun X hX => ?_⟩
    have w990265 : (fun k : σ => (ζ (d (d.symm k))).tow889322) = fun k => (ζ k).tow889322 := by
      funext k
      rw [d.apply_symm_apply]
    have h2 : (w889322.v361912 fun k : σ => (ζ (d (d.symm k))).tow889322).Y (fun o => w367021 d q (X o)) =
        (w889322.v361912 fun i : σ' => (ζ (d i)).tow889322).Y X :=
      w139585.w045219 d (fun i => (ζ (d i)).tow889322) X hX
    rw [w990265] at h2
    have h1 := hN (fun o => w367021 d q (X o)) (w723595 hb _ hX)
    rw [hcard]
    calc _ = dist (s.y.Y fun o => w367021 d q (X o))
          ((w889322.v361912 fun k : σ => (ζ k).tow889322).Y fun o => w367021 d q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ w463900 J'
    let J : ∀ k : σ, w.w514595 sc (Q' (d.symm k)) ((a k).w321324 h η) := fun k =>
      cast (congrArg (fun u => w.w514595 sc (Q' (d.symm k)) ((a u).w321324 h η)) (d.apply_symm_apply k))
        (J' (d.symm k))
    have hL := s.abv (fun k => Q' (d.symm k)) (fun k => hQ (d.symm k)) (fun k => w463900 (d.symm k)) J
    have hL2 := w155350 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d) (w367021 d q)
      (act' := w961946) (fun _ _ => rfl) hL
    rw [hcard]
    refine w445284 (fun A hA => ?_) hL2
    have w990265 : (fun k : σ => (J k).tow223076.tow889322) = fun k => (J' (d.symm k)).tow223076.tow889322 := by
      funext k
      exact w032752 (a := a) (d.apply_symm_apply k) (J' (d.symm k))
    show (w889322.v361912 fun k : σ => (J k).tow223076.tow889322).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) d (A o)) = _
    rw [w990265]
    exact w139585.w045219 d (fun i => (J' i).tow223076.tow889322) A hA
  · intro w789397 hG'
    let ζ₁ : ∀ k : σ, w551197 w sc q₁ ((b k).w321324 h η) := fun k =>
      cast (congrArg (fun u => w551197 w sc q₁ ((b u).w321324 h η)) (d.apply_symm_apply k)) (w789397 (d.symm k))
    have hG : ∀ k, w648824.w464626 (ζ₁ k) := fun k =>
      w904527 (a := b) (d.apply_symm_apply k) (w789397 (d.symm k)) (hG' (d.symm k))
    have hU := s.upper ζ₁ hG
    have w315701 := w155350 (w367021 d q) (w367021 d q₁) (act' := w961946) (fun _ _ => rfl) hU
    rw [hcard]
    refine w073360 (fun X hX => ?_) w315701
    have w990265 : (fun k : σ => (ζ₁ k).tow889322) = fun k => (w789397 (d.symm k)).tow889322 := by
      funext k
      exact w849030 (a := b) (d.apply_symm_apply k) (w789397 (d.symm k))
    have h2 : (w889322.v361912 fun k : σ => (w789397 (d.symm k)).tow889322).Y (fun o => w367021 d q₁ (X o)) =
        (w889322.v361912 fun i : σ' => (w789397 i).tow889322).Y X :=
      w139585.w045219 d (fun i => (w789397 i).tow889322) X hX
    show θ • w851296 w.A.tow058570 (fun o => w367021 d q₁ (X o)) ⊞₂
        c • (w889322.v361912 fun k : σ => (ζ₁ k).tow889322).Y (fun o => w367021 d q₁ (X o)) =
      θ • w851296 w.A.tow058570 X ⊞₂ c • (w889322.v361912 fun α : σ' => (w789397 α).tow889322).Y X
    rw [w990265, h2, w650098]

end w920300.v599355.w878660
