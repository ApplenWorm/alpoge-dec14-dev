module
public import P.M34069
public import P.M04769
public import P.M71440
public import P.M08787

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w148757

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

variable {w : w883580.w178017}

theorem w739020 {sc : w816080} {h η : ℝ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ']
    [DecidableEq σ'] (e : σ' ≃ σ) {g : σ → ℤ → ℕ} {q : ℕ} [NeZero q] {D R o ε lo U δ : ℝ}
    (S : w908784 w sc h η σ g q D R o ε lo U δ) :
    Nonempty (w908784 w sc h η σ' (fun α => g (e α)) q D R o ε lo U δ) := by
  have hcard : Real.sqrt (Fintype.card σ') = Real.sqrt (Fintype.card σ) := by
    rw [Fintype.card_congr e]
  have hb : v527728 (w878660.w367021 e q) := v477383.w546029 _
  refine ⟨⟨⟨fun α => S.st.ζ (e α), fun α => S.st.good (e α), v663963 (w878660.w367021 e q) hb S.st.y,
    w272972 hb S.st.rat, ?_⟩, ?_⟩⟩
  · intro X hX
    have h2 : (w889322.v361912 fun k : σ => (S.st.ζ (e (e.symm k))).tow889322).Y (fun o => w878660.w367021 e q (X o)) =
        (w889322.v361912 fun i : σ' => (S.st.ζ (e i)).tow889322).Y X :=
      w139585.w045219 e (fun i => (S.st.ζ (e i)).tow889322) X hX
    have w990265 : (fun k : σ => (S.st.ζ (e (e.symm k))).tow889322) = fun k => (S.st.ζ k).tow889322 := by
      funext k
      rw [e.apply_symm_apply]
    rw [w990265] at h2
    have h1 := S.st.w305471 (fun o => w878660.w367021 e q (X o)) (w723595 hb _ hX)
    rw [hcard]
    calc _ = dist (S.st.y.Y fun o => w878660.w367021 e q (X o))
          ((w889322.v361912 fun k : σ => (S.st.ζ k).tow889322).Y fun o => w878660.w367021 e q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1
  · intro Q' _ hQ w463900 J'
    let J : ∀ k : σ, w.w514595 sc (Q' (e.symm k)) ((w189047.w225257 (g k)).w321324 h η) := fun k =>
      cast (congrArg (fun u => w.w514595 sc (Q' (e.symm k)) ((w189047.w225257 (g u)).w321324 h η)) (e.apply_symm_apply k))
        (J' (e.symm k))
    have hL := S.abv (fun k => Q' (e.symm k)) (fun k => hQ (e.symm k)) (fun k => w463900 (e.symm k)) J
    have hL2 := w878660.w155350 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e) (w878660.w367021 e q)
      (act' := w961946) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine w878660.w445284 (fun A hA => ?_) hL2
    have w990265 : (fun k : σ => (J k).tow223076.tow889322) = fun k => (J' (e.symm k)).tow223076.tow889322 := by
      funext k
      exact w878660.w032752 (a := fun u => w189047.w225257 (g u)) (e.apply_symm_apply k) (J' (e.symm k))
    show (w889322.v361912 fun k : σ => (J k).tow223076.tow889322).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) e (A o)) = _
    rw [w990265]
    exact w139585.w045219 e (fun i => (J' i).tow223076.tow889322) A hA

def w422315 {Φ Φ' : Type} (e : Φ' ≃ Φ) (r : ℕ) : Φ' × Fin (r + 1) ≃ Φ × Fin (r + 1) where
  toFun α := (e α.1, α.2)
  invFun α := (e.symm α.1, α.2)
  left_inv α := by simp
  right_inv α := by simp

theorem w556042 {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ Φ' : Type} [Fintype Φ] [DecidableEq Φ] [Fintype Φ']
    [DecidableEq Φ'] (e : Φ' ≃ Φ) {q q₁ : ℕ} [NeZero q] [NeZero q₁] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ em : ℝ} (I : w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ em) :
    ∃ I' : w737879 w sc h η β r Φ' q q₁ (fun α => w914655 (e α.1, α.2)) k₀ D R o ν lo U δ δ₁ S Λ em,
      ∀ (ζ : ∀ α : Φ × Fin (r + 1), w551197 w sc q ((w914655 α).w321324 h η)) (e' : ℝ),
        w623087 I.y (w889322.v361912 fun α => (ζ α).tow889322) e' →
          w623087 I'.y (w889322.v361912 fun α : Φ' × Fin (r + 1) => (ζ (e α.1, α.2)).tow889322) e' := by
  have hcard : Real.sqrt (Fintype.card (Φ' × Fin (r + 1))) = Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := by
    rw [Fintype.card_congr (w422315 e r)]
  have hb : v527728 (w878660.w367021 (w422315 e r) q) := v477383.w546029 _
  refine ⟨⟨fun α j k => I.w575426 (e α.1, α.2) j k, fun α j k => I.w153901 (e α.1, α.2) j k,
    fun α j k hk => I.w695988 (e α.1, α.2) j k hk, fun α j k hk => I.w596659 (e α.1, α.2) j k hk,
    v663963 (w878660.w367021 (w422315 e r) q) hb I.y, w272972 hb I.rat, ?_, ?_, ?_, w892367 hb I.mod,
    I.w639505⟩, ?_⟩
  · have h0 : 0 ≤ w117493 I.y := by
      unfold w117493
      split_ifs
      · exact dist_nonneg
      · exact le_rfl
    unfold w117493
    split_ifs with hx
    · exact (w865476 I.y _ (w723595 hb _ hx.choose_spec)).symm.le.trans I.w847700
    · exact h0.trans I.w847700
  · intro Q' _ hQ w463900 J'
    let J : ∀ k : Φ × Fin (r + 1), w.w514595 sc (Q' ((w422315 e r).symm k)) ((w914655 k).w321324 h η) := fun k =>
      cast (congrArg (fun u => w.w514595 sc (Q' ((w422315 e r).symm k)) ((w914655 u).w321324 h η))
        ((w422315 e r).apply_symm_apply k)) (J' ((w422315 e r).symm k))
    have hL := I.abv (fun k => Q' ((w422315 e r).symm k)) (fun k => hQ ((w422315 e r).symm k))
      (fun k => w463900 ((w422315 e r).symm k)) J
    have hL2 := w878660.w155350 (Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (w422315 e r))
      (w878660.w367021 (w422315 e r) q) (act' := w961946) (fun _ _ => rfl) hL
    rw [← hcard] at hL2
    refine w878660.w445284 (fun A hA => ?_) hL2
    have w990265 : (fun k : Φ × Fin (r + 1) => (J k).tow223076.tow889322) =
        fun k => (J' ((w422315 e r).symm k)).tow223076.tow889322 := by
      funext k
      exact w878660.w032752 (a := w914655) ((w422315 e r).apply_symm_apply k) (J' ((w422315 e r).symm k))
    show (w889322.v361912 fun k : Φ × Fin (r + 1) => (J k).tow223076.tow889322).Y
      (fun o => Equiv.piCongrLeft' (fun α => ZMod (Q' α)) (w422315 e r) (A o)) = _
    rw [w990265]
    exact w139585.w045219 (w422315 e r) (fun i => (J' i).tow223076.tow889322) A hA
  · intro w789397 hG'
    have hU := I.upper (fun k => w789397 ((w422315 e r).symm k)) (fun k => hG' ((w422315 e r).symm k))
    have w315701 := w878660.w155350 (w878660.w367021 (w422315 e r) q) (w878660.w367021 (w422315 e r) q₁)
      (act' := w961946) (fun _ _ => rfl) hU
    rw [← hcard] at w315701
    refine w878660.w073360 (fun X hX => ?_) w315701
    exact w139585.w045219 (w422315 e r) (fun i => (w789397 i).tow889322) X hX
  · intro ζ e' hN X hX
    have h2 : (w889322.v361912 fun k => (ζ ((w422315 e r) ((w422315 e r).symm k))).tow889322).Y
        (fun o => w878660.w367021 (w422315 e r) q (X o)) =
        (w889322.v361912 fun i => (ζ (w422315 e r i)).tow889322).Y X :=
      w139585.w045219 (w422315 e r) (fun i => (ζ (w422315 e r i)).tow889322) X hX
    have w990265 : (fun k => (ζ ((w422315 e r) ((w422315 e r).symm k))).tow889322) =
        fun k => (ζ k).tow889322 := by
      funext k
      rw [(w422315 e r).apply_symm_apply]
    rw [w990265] at h2
    have h1 := hN (fun o => w878660.w367021 (w422315 e r) q (X o)) (w723595 hb _ hX)
    calc _ = dist (I.y.Y fun o => w878660.w367021 (w422315 e r) q (X o))
          ((w889322.v361912 fun k => (ζ k).tow889322).Y fun o => w878660.w367021 (w422315 e r) q (X o)) := by
          rw [h2]
          try rfl
      _ ≤ _ := h1

end w920300.v599355.w148757

