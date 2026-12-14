module

public import P.M00198

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w167928.w817360.w431368

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w357961.w080701.w063112

variable {w : w883580.w178017}

theorem w014474 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (e : Γ' ≃ Γ) (f : Δ' ≃ Δ) {act' : Γ' → Δ' → Γ'} {w005195 : w889322 w Γ'} {y' : w889322 w Δ'}
    (hact : ∀ a d, e (act' a d) = act (e a) (f d))
    (hξ : ∀ A : w131897 → Γ', w369767 A → w005195.Y A = ξ.Y fun o => e (A o))
    (hy : ∀ X : w131897 → Δ', w369767 X → y'.Y X = y.Y fun o => f (X o)) : Le act' w005195 y' δ := by
  have hbij : ∀ d, Function.Bijective fun a => act' a d := by
    intro d
    have h1 : (fun a => act' a d) = e.symm ∘ (fun b => act b (f d)) ∘ e := by
      funext a
      simp only [Function.comp_apply, ← hact, Equiv.symm_apply_apply]
    rw [h1]
    exact e.symm.bijective.comp ((h.1 (f d)).comp e.bijective)
  refine ⟨hbij, fun A X w611673 => ?_⟩
  have w315701 : w369767 fun o => (e (A o), f (X o)) :=
    w920300.v477383.w723595 (w920300.v477383.w546029 (e.prodCongr f)) _ w611673
  let g : Γ' × Δ' → Γ' × Δ' := fun p => (act' p.1 p.2, p.2)
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ hp
      simp only [g, Prod.mk.injEq] at hp
      obtain ⟨h1, rfl⟩ := hp
      rw [(hbij d).1 h1]
    · rintro ⟨b, d⟩
      obtain ⟨a, ha⟩ := (hbij d).2 b
      exact ⟨(a, d), by simp only [g, ha]⟩
  have hA : w369767 A := w369767.v206528 (E := A) (E' := X) w611673
  have hX : w369767 X := w369767.snd (E := A) (E' := X) w611673
  have hg' : w369767 fun o => (act' (A o) (X o), X o) :=
    w920300.v477383.w723595 (w920300.v477383.w546029 (Equiv.ofBijective g hg)) _ w611673
  have hA' : w369767 fun o => act' (A o) (X o) := w369767.v206528 (E := fun o => act' (A o) (X o)) (E' := X) hg'
  rw [hξ A hA, hξ _ hA', hy X hX]
  have w990265 : (fun o => e (act' (A o) (X o))) = fun o => act (e (A o)) (f (X o)) := funext fun o => hact _ _
  rw [w990265]
  exact h.2 _ _ w315701

theorem w856013 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] [Nonempty Γ] [Nonempty Δ] {act : Γ → Δ → Γ}
    {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) : 0 ≤ δ := by
  obtain ⟨E, J, -, hE, -⟩ := w945056 (Γ × Δ) ∅
  exact dist_nonneg.trans (h.2 (fun o => (E o).1) (fun o => (E o).2) hE)

theorem w829394 {σ : Type} [Fintype σ] [DecidableEq σ] (N : ℕ) {Γ : σ × Fin N → Type}
    [∀ k, Fintype (Γ k)] (F : ∀ k, w889322 w (Γ k)) (X : w131897 → ∀ k, Γ k) (hX : w369767 X) :
    (w889322.v361912 fun l : Fin N => w889322.v361912 fun i : σ => F (i, l)).Y (fun o l i => X o (i, l)) = (w889322.v361912 F).Y X := by
  obtain ⟨hU, hI⟩ := (w834876 (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : σ × Fin N, w521195 ((F k).Y fun ω => X ω k) ∧ v050344 (fun ω => X ω k) ((F k).Y fun ω => X ω k) :=
    fun k => ⟨w755866 w.A.prod ((F k).mean _ (hU k)), (F k).fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := w525773 hI hx
  have hp := hK.w010747 hmem
  have hc := hK.w132189 (s := Finset.univ) (t := Finset.univ)
    (u := fun (i : σ) (l : Fin N) => (F (i, l)).Y fun ω => X ω (i, l)) (fun i _ l _ => hmem (i, l))
  exact (hp.trans hc).symm

theorem w290026 (σ : Type) [Fintype σ] (N : ℕ) (δ : ℝ) :
    Real.sqrt (∑ _l : Fin N, (δ * Real.sqrt (Fintype.card σ)) ^ 2) =
      |δ| * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [show (N : ℝ) * (δ ^ 2 * (Fintype.card σ : ℝ)) = δ ^ 2 * ((Fintype.card σ * N : ℕ) : ℝ) by push_cast; ring]
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq_eq_abs]

end w920300.v468098.w167928.w817360.w431368

namespace w920300.v468098.w167928.w817360

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.v468098.w167928.w008885

variable {w : w883580.w178017}

theorem w297026 {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {θ : ℝ≥0} {K P : σ → w189047}
    {e ex e₃ : ℕ} {D R o ε S Λ em lo U δ δ₁ : ℝ}
    (w415444 : w045493 w sc h η σ θ K P e ex e₃ D R o ε S Λ em lo U δ δ₁) (N : ℕ) :
    (∀ (Q : σ × Fin N → ℕ) [∀ k, NeZero (Q k)], (∀ k, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ Q k) →
        (∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) → ∀ J : ∀ k, w.w514595 sc (Q k) (w858600 h η P k.1),
          Le v717220.w481745 (w889322.v361912 fun k => (J k).tow223076.tow889322)
            (w545507 N (w449164 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) w415444.st.y))
            (δ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ))) ∧
      ∀ ζ : ∀ k : σ × Fin N, w551197 w sc (2 ^ e₃) (w858600 h η P k.1), (∀ k, w648824.w464626 (ζ k)) →
        Le (w603319 (v717220.w282623 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
          (w545507 N (w449164 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) w415444.st.y)) (w889322.v361912 fun k => (ζ k).tow889322)
          (δ₁ * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ)) := by
  classical
  let f : (∀ k : (σ ⊕ σ) × Fin N, ZMod (Sum.elim (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) k.1)) ≃
      (Fin N → Box (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex))) :=
    { toFun := fun X l => w991289 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e) (fun s => X (s, l))
      invFun := fun Y k => (w991289 (fun _ : σ => 2 ^ ex) (fun _ : σ => 2 ^ e)).symm (Y k.2) k.1
      left_inv := fun X => by funext k; simp only [Equiv.symm_apply_apply]
      right_inv := fun Y => by funext l; simp only [Equiv.apply_symm_apply] }
  have hbound : ∀ (δ' : ℝ), (N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ') →
      Real.sqrt (∑ _l : Fin N, (δ' * Real.sqrt (Fintype.card σ)) ^ 2) ≤
        δ' * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) := by
    intro δ' w472162
    rw [w431368.w290026]
    rcases w472162 with h0 | h0 | h0
    · subst h0; simp
    · simp [Fintype.card_eq_zero]
    · rw [abs_of_nonneg h0]
  have w869464 : ∀ (δ' : ℝ), (∀ l : Fin N, Nonempty σ → 0 ≤ δ' * Real.sqrt (Fintype.card σ)) →
      N = 0 ∨ IsEmpty σ ∨ 0 ≤ δ' := by
    intro δ' h
    by_cases hN : N = 0
    · exact Or.inl hN
    by_cases hσ : IsEmpty σ
    · exact Or.inr (Or.inl hσ)
    refine Or.inr (Or.inr ?_)
    have w713276 : Nonempty σ := not_isEmpty_iff.mp hσ
    have h0 := h ⟨0, Nat.pos_of_ne_zero hN⟩ w713276
    have hpos : 0 < Real.sqrt (Fintype.card σ) := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
    by_contra hneg
    have hlt : δ' < 0 := lt_of_not_ge hneg
    nlinarith
  refine ⟨fun Q _ w146387 w376242 J => ?_, fun ζ hζ => ?_⟩
  · have hl : ∀ l : Fin N, Le w571212 (w889322.v361912 fun i => (J (i, l)).tow223076.tow889322) w415444.st.y
        (δ * Real.sqrt (Fintype.card σ)) := fun l =>
      w415444.w403448 (fun i => Q (i, l)) (fun i => w146387 (i, l)) (fun i => w376242 (i, l)) (fun i => J (i, l))
    have hP := v477383.w361091 hl
    let c : (∀ k : σ × Fin N, ZMod (Q k)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (Q (i, l))) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := w431368.w014474 hP c f
      (act' := v717220.w481745) (w005195 := w889322.v361912 fun k => (J k).tow223076.tow889322)
      (y' := w545507 N (w449164 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) w415444.st.y))
      (fun a d => rfl)
      (fun A hA => (w431368.w829394 N (fun k => (J k).tow223076.tow889322) A hA).symm)
      (fun X _ => rfl)
    exact v477383.w879698 hT (hbound δ (w869464 δ fun l _ => w431368.w856013 (hl l)))
  · have hl : ∀ l : Fin N, Le w612134 w415444.st.y (w889322.v361912 fun i => (ζ (i, l)).tow889322)
        (δ₁ * Real.sqrt (Fintype.card σ)) := fun l =>
      w415444.upper (fun i => ζ (i, l)) (fun i => hζ (i, l))
    have hP := v477383.w361091 hl
    let c : (∀ k : σ × Fin N, ZMod (2 ^ e₃)) ≃ (∀ l : Fin N, ∀ i : σ, ZMod (2 ^ e₃)) :=
      { toFun := fun a l i => a (i, l)
        invFun := fun b k => b k.2 k.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hT := w431368.w014474 hP f c
      (act' := w603319 (v717220.w282623 (σ₀ := σ) fun (d : ∀ k : σ × Fin N, ZMod (2 ^ e₃)) k => ((d k).val : ℤ)))
      (w005195 := w545507 N (w449164 (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex) w415444.st.y))
      (y' := w889322.v361912 fun k => (ζ k).tow889322)
      (fun a d => by
        funext l s
        cases s with
        | inl i =>
          show a (Sum.inr i, l) + (((0 : ℤ)) : ZMod _) = a (Sum.inr i, l)
          rw [Int.cast_zero, add_zero]
        | inr i =>
          show a (Sum.inl i, l) + ((((d (i, l)).val : ℤ)) : ZMod _) = a (Sum.inl i, l) + ((d (i, l)).val : ZMod _)
          rw [Int.cast_natCast])
      (fun X _ => rfl)
      (fun X hX => (w431368.w829394 N (fun k => (ζ k).tow889322) X hX).symm)
    exact v477383.w879698 hT (hbound δ₁ (w869464 δ₁ fun l _ => w431368.w856013 (hl l)))

end w920300.v468098.w167928.w817360
