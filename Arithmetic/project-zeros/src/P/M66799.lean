module

public import P.M34069
public import P.M19922
public import P.M24199
public import P.M67472
public import P.M05874
public import P.M67785
public import P.M97679
public import P.M59365
public import P.M00916
public import P.M23067
public import P.M50030

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

open Classical

variable {w : w883580.w178017}

namespace w895936

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r N : ℕ}

def split (Φ : Type) (r N : ℕ) : Fin N × (Φ × Fin (r + 1)) ≃ (Φ × Fin N) × Fin (r + 1) where
  toFun p := ((p.2.1, p.1), p.2.2)
  invFun β := (β.1.2, (β.1.1, β.2))
  left_inv _ := rfl
  right_inv _ := rfl

def w081356 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ (i : Fin N) (α : Φ × Fin (r + 1)), Γ ((α.1, i), α.2) where
  toFun X i α := X ((α.1, i), α.2)
  invFun Y β := Y β.1.2 (β.1.1, β.2)
  left_inv _ := rfl
  right_inv _ := rfl

def w767828 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} :
    (∀ β, Γ β) ≃ ∀ p : Fin N × (Φ × Fin (r + 1)), Γ (split Φ r N p) where
  toFun X p := X (split Φ r N p)
  invFun Y β := Y ((split Φ r N).symm β)
  left_inv _ := rfl
  right_inv _ := rfl

theorem w021713 {Γ : (Φ × Fin N) × Fin (r + 1) → Type} [∀ β, Fintype (Γ β)] (G : ∀ β, w889322 w (Γ β))
    (X : w131897 → ∀ β, Γ β) (hX : w369767 X) :
    (w889322.v361912 G).Y X = (w889322.v361912 fun i : Fin N => w889322.v361912 fun α : Φ × Fin (r + 1) => G ((α.1, i), α.2)).Y
      fun o => w081356 (X o) := by
  rw [w920300.v468098.w784141.w045219 (split Φ r N) G X hX]
  exact w920300.v468098.w784141.w659006 (fun p => G (split Φ r N p)) _
    (w723595 (v477383.w546029 w767828) X hX)

theorem w795291 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : v527728 fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w995287 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ w005195 : w889322 w Γ}
    {y y' : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, w369767 X → w005195.Y X = ξ.Y X)
    (hy : ∀ X, w369767 X → y'.Y X = y.Y X) : Le act w005195 y' δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  have hA : w369767 A := w723595 w668252 _ w611673
  have hX : w369767 X := w723595 w650351 _ w611673
  have hB : w369767 fun o => act (A o) (X o) := w723595 (w795291 h.1) _ w611673
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X w611673

theorem w562765 {Γ : Type} [Fintype Γ] (y : w889322 w Γ) : 0 ≤ w117493 y := by
  unfold w117493
  split_ifs
  · exact dist_nonneg
  · exact le_rfl

theorem w296407 (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

theorem w188815 (Φ : Type) [Fintype Φ] (r N : ℕ) :
    ((N * Fintype.card (Φ × Fin (r + 1)) : ℕ) : ℝ) = Fintype.card ((Φ × Fin N) × Fin (r + 1)) := by
  push_cast [Fintype.card_prod, Fintype.card_fin]
  ring

end w895936

open w895936 in
theorem w737879.w427422 {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ : ℕ} [NeZero q] [NeZero q₁] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ w943200 w801927 em : ℝ} {S S₁ w480636 : ℝ} (hr : w142918 S S₁ w480636) (N : ℕ) (hN1 : 1 ≤ N)
    (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) (hδ : 0 ≤ δ) (hδ₁ : 0 ≤ δ₁)
    (I : w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ w943200 w801927 em) :
    ∃ I' : w737879 w sc h η β r (Φ × Fin N) q q₁ (fun α => w914655 (α.1.1, α.2)) k₀
        (N * D + S₁ ^ 5 * Real.log S) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁)
        (Real.sqrt N * o + 1 / S₁) (Real.sqrt N * ν) lo U δ δ₁ w943200 (N * w801927)
        (N * em),
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), w551197 w sc q ((w914655 α).w321324 h η)) (e' : ℝ), 0 ≤ e' →
        w623087 I.y (w889322.v361912 fun α => (ζ α).tow889322) e' →
          w623087 I'.y (w889322.v361912 fun α : (Φ × Fin N) × Fin (r + 1) => (ζ (α.1.1, α.2)).tow889322)
            (Real.sqrt N * e') := by
  have hbx := v477383.w546029 (w081356 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q))
  set y' : w889322 w (w502244.Box fun _ : (Φ × Fin N) × Fin (r + 1) => q) :=
    v663963 (w081356 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q)) hbx (w889322.v361912 fun _ : Fin N => I.y)
    with hy'
  have hM : ∀ c : ℝ, 0 ≤ c → Real.sqrt (∑ _i : Fin N, (c * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2) =
      c * Real.sqrt (Fintype.card ((Φ × Fin N) × Fin (r + 1))) := by
    intro c hc
    rw [w920300.v468098.w784141.w955594 N _ (mul_nonneg hc (Real.sqrt_nonneg _)), w188815]
  refine ⟨{
    w575426 := fun α j k => I.w575426 (α.1.1, α.2) j k
    w153901 := fun α j k => I.w153901 (α.1.1, α.2) j k
    w695988 := fun α j k hk => I.w695988 (α.1.1, α.2) j k hk
    w596659 := fun α j k hk => I.w596659 (α.1.1, α.2) j k hk
    y := y'
    rat := w272972 hbx (v477383.w772143 hr hR hN₁ hD I.rat I.w847700 hN h1)
    w847700 := ?_
    abv := ?_
    upper := ?_
    mod := w892367 hbx (w920300.v468098.w211720.w283755 fun _ => I.mod)
    w639505 := I.w639505 }, ?_⟩
  ·
    by_cases hX : ∃ X : w131897 → w502244.Box (fun _ : (Φ × Fin N) × Fin (r + 1) => q), w369767 X
    · obtain ⟨X, hX⟩ := hX
      rw [w865476 _ X hX]
      have w512847 : w369767 fun o => w081356 (Γ := fun _ => ZMod q) (X o) := w723595 hbx X hX
      have h0 : w623087 I.y (v477383.v665726 : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)) (w117493 I.y) := by
        intro Z hZ'
        rw [w865476 I.y Z hZ']
        exact le_of_eq rfl
      have h2 := w623087.v361912 (F := fun _ : Fin N => I.y) (F' := fun _ => v477383.v665726) (e := fun _ => w117493 I.y)
        (fun _ => h0) _ w512847
      have hz : (w889322.v361912 fun _ : Fin N => (v477383.v665726 : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q))).Y
          (fun o => w081356 (Γ := fun _ => ZMod q) (X o)) = 0 :=
        w357961.w080701.w352282.w131576 fun _ _ => rfl
      rw [hz, w296407 N (w562765 I.y)] at h2
      calc w225675 (y'.Y X) = dist ((w889322.v361912 fun _ : Fin N => I.y).Y fun o => w081356 (Γ := fun _ => ZMod q) (X o)) 0 :=
            rfl
        _ ≤ Real.sqrt N * w117493 I.y := h2
        _ ≤ Real.sqrt N * ν := mul_le_mul_of_nonneg_left I.w847700 (Real.sqrt_nonneg _)
    · rw [w117493, dif_neg hX]
      exact mul_nonneg (Real.sqrt_nonneg _) (le_trans (w562765 I.y) I.w847700)
  ·
    intro Q _ hQ hlo J
    have hi : ∀ i : Fin N, Le w961946 (w889322.v361912 fun α : Φ × Fin (r + 1) => (J ((α.1, i), α.2)).tow223076.tow889322) I.y
        (δ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.abv (fun α => Q ((α.1, i), α.2)) (fun α => hQ _) (fun α => hlo _) (fun α => J ((α.1, i), α.2))
    have h2 := w854150 (w361091 (act := fun _ => w961946) hi) hbx
    have h3 := w522502 h2 (w081356 (Φ := Φ) (r := r) (N := N) (Γ := fun β => ZMod (Q β)))
    have h4 := w995287 (act := w961946) (w005195 := w889322.v361912 fun β => (J β).tow223076.tow889322) (y' := y') h3
      (fun X hX => w021713 _ X hX) (fun _ _ => rfl)
    rw [hM δ hδ] at h4
    exact h4
  ·
    intro ζ₁ hG
    have hi : ∀ i : Fin N, Le w961946 I.y (w889322.v361912 fun α : Φ × Fin (r + 1) => (ζ₁ ((α.1, i), α.2)).tow889322)
        (δ₁ * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) := fun i =>
      I.upper (fun α => ζ₁ ((α.1, i), α.2)) fun α => hG _
    have h2 := w522502 (w361091 (act := fun _ => w961946) hi) (w081356 (Φ := Φ) (r := r) (N := N)
      (Γ := fun _ => ZMod q))
    have h3 := w854150 h2 (v477383.w546029 (w081356 (Φ := Φ) (r := r) (N := N) (Γ := fun _ => ZMod q₁)))
    have h4 := w995287 (act := w961946) (w005195 := y') (y' := w889322.v361912 fun β => (ζ₁ β).tow889322) h3
      (fun _ _ => rfl) (fun X hX => w021713 _ X hX)
    rw [hM δ₁ hδ₁] at h4
    exact h4
  ·
    intro ζ e' he w993545 X hX
    have h2 := w623087.v361912 (F := fun _ : Fin N => I.y) (F' := fun _ => w889322.v361912 fun α => (ζ α).tow889322) (e := fun _ => e')
      (fun _ => w993545)
    have h3 := w623087.v663963 hbx h2 X hX
    rw [w296407 N he] at h3
    rw [w021713 _ X hX]
    exact h3

end w920300.v599355
