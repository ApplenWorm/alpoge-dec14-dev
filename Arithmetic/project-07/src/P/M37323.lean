module

public import P.M54745

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w357961.w075803.w110713
open w080701

section w369767
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
theorem w523873 {E : w131897 → Γ} (h : w369767 E) (e : Γ ≃ Δ) : w369767 fun ω => e (E ω) := h.comp (w546029 e)
theorem w866054 {E : w131897 → Γ} (h : w369767 E) : w369767 fun ω (_ : Unit) => E ω :=
  w523873 h (Equiv.funUnique Unit Γ).symm
theorem w644385 {E : Fin 2 → w131897 → Γ} : (w369767 fun ω α => E α ω) ↔ w369767 (v908891 (E 0) (E 1)) := by
  refine ⟨fun h => w523873 h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert w523873 h (finTwoArrowEquiv Γ).symm using 1
  funext ω α
  fin_cases α <;> rfl
theorem w082672 [AddCommGroup Γ] {A B : w131897 → Γ} (h : w369767 (v908891 A B)) : w369767 (v908891 (fun ω => A ω + B ω) B) := by
  obtain ⟨hA, hB, hi⟩ := w250976.1 h
  obtain ⟨h₁, h₂⟩ := hi.w381272 hA fun b => Equiv.addRight b
  exact w250976.2 ⟨h₁, hB, h₂⟩
theorem w856947 {E : w131897 → Γ} (h : w369767 E) (A : Finset Γ) :
    v780494 (fun ω => E ω ∈ A) ≤ A.card / Fintype.card Γ := by
  have e : {ω | E ω ∈ A} = ⋃ c ∈ A, {ω | E ω = c} := by ext ω; simp
  have one : ∀ c, w682678.real {ω | E ω = c} = 1 / Fintype.card Γ := h.2
  rw [v780494, e]
  refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
  simp [one, div_eq_mul_inv]
theorem w093035 [AddCommGroup Γ] {Z : w131897 → Γ} (h : Loc Z) : H Z ≤ Real.log (Fintype.card Γ) := by
  obtain ⟨E, hE, hi⟩ := w264918 Γ h
  have hS : w369767 fun ω => E ω + Z ω := (hi.w381272 hE fun z => Equiv.addRight z).1
  have h₁ : H (v908891 E Z) ≤ H (v908891 E fun ω => E ω + Z ω) := w899499 (hE.1.v908891 hS.1) fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_left_cancel (e₂.trans (congrArg (· + Z ω') e₁.symm)))
  have h₂ := w011795 hE.1 hS.1
  rw [hi.H, hE.H] at h₁
  rw [hE.H, hS.H] at h₂
  linarith
end w369767

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := measureReal_nonneg
theorem w344807 {A A' : w131897 → Prop} (h : ∀ ω, A ω → A' ω) : v780494 A ≤ v780494 A' := measureReal_mono h

theorem w458821 {S : w131897 → ℕ} (h : Loc S) {q : ℕ} (hS : ∀ ω, S ω < 2 * q) :
    H S - H (fun ω => S ω % q) ≤ Real.log 2 := by
  have w572131 : Loc fun ω => S ω % q := h.comp (· % q)
  have w863886 : Loc fun ω => ((S ω / q : ℕ) : ZMod 2) := h.comp fun s => ((s / q : ℕ) : ZMod 2)
  have h₁ : H S ≤ H (v908891 (fun ω => S ω % q) fun ω => ((S ω / q : ℕ) : ZMod 2)) :=
    w899499 (w572131.v908891 w863886) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      have small : ∀ ω, S ω / q % 2 = S ω / q := fun ω =>
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hS ω))
      rw [ZMod.natCast_eq_natCast_iff', small, small] at e₂
      rw [← Nat.div_add_mod (S ω) q, ← Nat.div_add_mod (S ω') q, e₂, show S ω % q = S ω' % q from e₁]
  have h₂ := w011795 w572131 w863886
  have h₃ := w093035 w863886
  rw [ZMod.card, Nat.cast_ofNat] at h₃
  linarith

theorem w340956 {π ε a b : ℝ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε : ε ≤ 1 / 2) (ha : 0 ≤ a) (hab : a ≤ b) :
    Real.binEntropy π + π * a ≤ Real.binEntropy ε + ε * b :=
  add_le_add (Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h)
    (mul_le_mul h hab ha (h0.trans h))

theorem w268089 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : w131897) : w454046 q l ω < q :=
  (ω (v558972 q l)).2.trans_eq (Nat.sub_add_cancel hq)
def w927601 (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun y := (y : ℕ)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv y := Fin.ext (ZMod.val_cast_of_lt y.2)
def v004607 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (ω : w131897) : Fin q := ⟨w454046 q l ω, w268089 hq l ω⟩
theorem w455815 {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) : w369767 (v908891 (v004607 hq l₁) (v004607 hq l₂)) := by
  have : NeZero q := ⟨by omega⟩
  have inj : Function.Injective ![l₁, l₂] := by
    intro a b e
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have he : ∀ l ω, w927601 q (v724479 q l ω) = v004607 hq l ω := fun l ω => Fin.ext (ZMod.val_cast_of_lt (w268089 hq l ω))
  have := w523873 (w644385.1 (w750216 hq ⟨_, inj⟩)) ((w927601 q).prodCongr (w927601 q))
  simpa [he] using this

def w253430 {M q : ℕ} (h : M ≤ q) : Fin q × Fin M ≃ Fin M × Fin q where
  toFun x := if hx : x.1 < M then (⟨x.1, hx⟩, x.2.castLE h) else (x.2, x.1)
  invFun y := if hy : y.2 < M then (y.1.castLE h, ⟨y.2, hy⟩) else (y.2, y.1)
  left_inv x := by by_cases hx : (x.1 : ℕ) < M <;> simp [hx]
  right_inv y := by by_cases hy : (y.2 : ℕ) < M <;> simp [hy]

theorem w836453 {Γ Δ : Type} [Fintype Δ] {M q : ℕ} (hM : 0 < M) (h : M ≤ q) {E : w131897 → Γ} {X : w131897 → Fin q}
    {Z : w131897 → Δ} (hu : w369767 (v908891 X Z)) (hi : Indep E (v908891 X Z)) :
    ∃ Y : w131897 → Fin M, w369767 (v908891 Y Z) ∧ Indep E (v908891 Y Z) ∧ v780494 (fun ω => (X ω : ℕ) ≠ Y ω) ≤ (q - M : ℕ) / q := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  obtain ⟨U, hU, w969483⟩ := w264918 (Fin M) (hi.1.v908891 hu.1)
  have h₁ : w369767 (v908891 U (v908891 X Z)) :=
    w250976.2 ⟨hU, hu, w969483.mono (fun _ _ e => e) fun _ _ e => congrArg Prod.snd e⟩
  let e : Fin M × Fin q × Δ ≃ (Fin M × Δ) × Fin q :=
    (Equiv.prodAssoc _ _ _).symm.trans (((Equiv.prodComm _ _).trans (w253430 h)).prodCongr (Equiv.refl Δ)) |>.trans
      ((Equiv.prodAssoc _ _ _).trans (((Equiv.refl _).prodCongr (Equiv.prodComm _ _)).trans
        (Equiv.prodAssoc _ _ _).symm))
  refine ⟨fun ω => (w253430 h (X ω, U ω)).1, ?_, ?_, ?_⟩
  · exact (w250976 (E' := fun ω => (w253430 h (X ω, U ω)).2).1 (w523873 h₁ e)).1
  · refine (w969483.v084743 hi).2.mono (fun _ _ e => e) fun ω ω' e => ?_
    simp only [v908891, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1, e.2.1], e.2.2⟩
  · have hX := (w250976.1 hu).1
    refine (w344807 fun ω hω => ?_).trans ((w856947 hX (Finset.univ.filter fun x => M ≤ (x : ℕ))).trans ?_)
    · rw [Finset.mem_filter_univ]
      by_contra hx
      exact hω (by simp [w253430, not_le.1 hx])
    · rw [Fintype.card_fin, ← Nat.card_Ico]
      gcongr
      exact Finset.card_le_card_of_injOn Fin.val (fun x hx => by simpa using hx) Fin.val_injective.injOn

theorem w144128 {Γ : Type} {N q l₁ l₂ : ℕ} [NeZero N] (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hN : N ≤ q) {E : w131897 → Γ}
    (hi : Indep E (v908891 (w454046 q l₁) (w454046 q l₂))) : ∃ Y : w131897 → ℕ, (∀ ω, Y ω < q) ∧ w369767 (fun ω => (Y ω : ZMod N)) ∧
      Indep (fun ω => (Y ω : ZMod N)) (v908891 (fun ω => Y ω / N) (w454046 q l₂)) ∧ Indep E (v908891 Y (w454046 q l₂)) ∧
      v780494 (fun ω => w454046 q l₁ ω ≠ Y ω) ≤ N / q := by
  have w595136 := NeZero.pos N
  obtain ⟨Y, hu, hY, w305471⟩ := w836453 (M := q / N * N) (Nat.mul_pos (Nat.div_pos hN w595136) w595136)
    (Nat.div_mul_le_self q N) (w455815 hq hl) (hi.mono (fun _ _ e => e) fun ω ω' e => by
      simp only [v908891, Prod.mk.injEq, v004607, Fin.mk.injEq] at e ⊢
      exact e)
  let e : Fin (q / N * N) × Fin q ≃ ZMod N × Fin (q / N) × Fin q :=
    ((finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans
      ((w927601 N).symm.prodCongr (Equiv.refl _)))).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  have res : ∀ ω, (w927601 N).symm (Y ω).modNat = ((Y ω : ℕ) : ZMod N) := fun ω => ZMod.natCast_mod _ N
  obtain ⟨h₁, -, h₂⟩ := (w250976 (E := fun ω => (w927601 N).symm (Y ω).modNat)
    (E' := v908891 (fun ω => (Y ω).divNat) (v004607 hq l₂))).1 (w523873 hu e)
  simp only [res] at h₁ h₂
  refine ⟨fun ω => Y ω, fun ω => (Y ω).2.trans_le (Nat.div_mul_le_self q N), h₁,
    h₂.mono (fun _ _ e => e) fun ω ω' e => ?_, hY.mono (fun _ _ e => e) fun ω ω' e => ?_, w305471.trans ?_⟩
  · simpa only [v908891, Prod.mk.injEq, v004607, Fin.ext_iff, Fin.coe_divNat] using e
  · simpa only [v908891, Prod.mk.injEq, v004607, Fin.ext_iff] using e
  · gcongr
    have := Nat.lt_div_mul_add (a := q) w595136
    omega

end w357961.w075803.w110713
