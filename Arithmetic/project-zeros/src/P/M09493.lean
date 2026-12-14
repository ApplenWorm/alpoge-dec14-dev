module
public import P.M04396
public import P.M63279
public import P.M48249
public import P.M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w046837

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

open Classical

variable {w : w883580.w178017}

private theorem w932756 {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => w961946 a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [w961946] using this
  · funext i
    simp [w961946]

theorem w125834 {sc : w816080} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {N : ℕ}
    {q : σ₁ ⊕ σ₀ → ℕ} [∀ α, NeZero (q α)] {p : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}
    (y : w889322 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)))
    (h : w648824.w974681 sc (fun k : (σ₁ ⊕ σ₀) × Fin N => p k.1) y lo U δ)
    {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)] (w686030 : ∀ j, (q (Sum.inr j) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (w648076 : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U) (J₀ : ∀ j, w.w514595 sc (Q₀ j) (p (Sum.inr j)))
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (hQ : ∀ k, (q (Sum.inl k.1) : ℝ) * sc.T ^ 10 ≤ Q k)
    (hQl : ∀ k, lo ≤ Real.log (Q k) ∧ Real.log (Q k) ≤ U) (J : ∀ k, w.w514595 sc (Q k) (p (Sum.inl k.1))) :
    Le v468098.v717220.w481745 (w889322.v361912 fun k => (J k).tow223076.tow889322) y
      (δ * Real.sqrt (Fintype.card ((σ₁ ⊕ σ₀) × Fin N))) := by
  let w553413 : (σ₁ ⊕ σ₀) × Fin N → ℕ := fun k => Sum.elim (fun s => Q (s, k.2)) Q₀ k.1
  have hQf : ∀ k, NeZero (w553413 k) := fun k => by
    rcases k with ⟨s | j, i⟩
    · exact (inferInstance : NeZero (Q (s, i)))
    · exact (inferInstance : NeZero (Q₀ j))
  let w353905 : ∀ k, w.w514595 sc (w553413 k) (p k.1) := fun k =>
    Prod.rec (motive := fun k => w.w514595 sc (w553413 k) (p k.1))
      (fun s i => Sum.rec (motive := fun s => w.w514595 sc (w553413 (s, i)) (p s)) (fun s => J (s, i)) (fun j => J₀ j) s) k
  have w711447 : ∀ k, (q k.1 : ℝ) * sc.T ^ 10 ≤ w553413 k := by
    rintro ⟨s | j, i⟩
    · exact hQ (s, i)
    · exact w686030 j
  have w101798 : ∀ k, lo ≤ Real.log (w553413 k) ∧ Real.log (w553413 k) ≤ U := by
    rintro ⟨s | j, i⟩
    · exact hQl (s, i)
    · exact w648076 j
  have w649543 := h w553413 w711447 w101798 w353905
  let d : (σ₁ × Fin N) ⊕ (σ₀ × Fin N) ≃ (σ₁ ⊕ σ₀) × Fin N := (Equiv.sumProdDistrib σ₁ σ₀ (Fin N)).symm
  let e := (w648824.w313860 d.symm w553413).symm
  have h3 := w522502 w649543 e
  have hfst : ∀ (pr : (∀ a, ZMod (w553413 (d (Sum.inl a)))) × (∀ b, ZMod (w553413 (d (Sum.inr b)))))
      (w396367 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)),
      (e.symm (w961946 (e pr) w396367)).1 = v468098.v717220.w481745 (Q := Q) pr.1 w396367 := by
    intro pr w396367
    funext a
    have h1 : e pr (d (Sum.inl a)) = pr.1 a :=
      congrArg (fun z => z.1 a) ((w648824.w313860 d.symm w553413).apply_symm_apply pr)
    show e pr (d (Sum.inl a)) + ((w396367 (d (Sum.inl a))).val : ZMod (w553413 (d (Sum.inl a)))) = _
    rw [h1]
    rfl
  have h4 := w432844 (w643525 := fun (B : ∀ a, ZMod (Q a)) (w396367 : ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1)) =>
      v468098.v717220.w481745 (Q := Q) B w396367)
    (fun w396367 => w932756 (fun a : σ₁ × Fin N => w396367 (Sum.inl a.1, a.2))) hfst h3
  have hn : v477383.w623087 (push (v663963 e (v477383.w546029 e) (w889322.v361912 fun k => (w353905 k).tow223076.tow889322)))
      (w889322.v361912 fun k => (J k).tow223076.tow889322) 0 := by
    intro X hX
    have w489992 : push (v663963 e (v477383.w546029 e) (w889322.v361912 fun k => (w353905 k).tow223076.tow889322)) =
        w502244.w505920 d (w889322.v361912 fun k => (w353905 k).tow223076.tow889322) := by
      unfold w502244.w505920
      congr 1
      exact w502244.w708697 (w502244.w193664 d).symm _ _ _
    rw [w489992, w502244.w258465 d (fun k => (w353905 k).tow223076.tow889322) X hX]
    exact le_of_eq (dist_self _)
  have w911673 := w257263 h4 hn
  exact w879698 w911673 (le_of_eq (by ring))

end w920300.v599355.w046837
