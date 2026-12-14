module
public import P.M08298
import P.M54249
import P.M62551
import P.M89781
import P.M01722
import P.M17797
import P.M74183
import P.M48550

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w465896

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem w361091 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, w889322 w (Γ α)} {G : ∀ α, w889322 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (w889322.v361912 F) (w889322.v361912 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  refine ⟨fun d => ?_, fun A X w611673 => ?_⟩
  · have hb : ∀ α, Function.Bijective fun a => act α a (d α) := fun α => (h α).1 (d α)
    refine ⟨fun a a' he => funext fun α => (hb α).1 (congrFun he α), fun c => ?_⟩
    choose a ha using fun α => (hb α).2 (c α)
    exact ⟨a, funext ha⟩
  ·
    set Z : ∀ α, w131897 → Γ α × Δ α := fun α o => (A o α, X o α) with w508491
    let e : ((∀ α, Γ α) × (∀ α, Δ α)) ≃ ∀ α, Γ α × Δ α :=
      { toFun := fun p α => (p.1 α, p.2 α)
        invFun := fun f => (fun α => (f α).1, fun α => (f α).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have w336062 : w369767 fun o α => Z α o :=
      v477383.w723595 (v477383.w546029 e) _ w611673
    obtain ⟨w512847, w418712⟩ := w834876.1 w336062
    have hA : ∀ α, w369767 fun o => A o α := fun α =>
      v477383.w723595 (v477383.w668252 (Γ := Γ α) (Φ := Δ α)) _ (w512847 α)
    have hX : ∀ α, w369767 fun o => X o α := fun α =>
      v477383.w723595 (v477383.w650351 (Φ := Γ α) (Γ := Δ α)) _ (w512847 α)
    have hM : ∀ α, w369767 fun o => act α (A o α) (X o α) := by
      intro α
      have hg : Function.Bijective fun p : Γ α × Δ α => (act α p.1 p.2, p.2) := by
        constructor
        · rintro ⟨a, b⟩ ⟨a', b'⟩ he
          simp only [Prod.mk.injEq] at he
          obtain ⟨h1, rfl⟩ := he
          simp only [Prod.mk.injEq, and_true]
          exact ((h α).1 b).1 h1
        · rintro ⟨c, b⟩
          obtain ⟨a, ha⟩ := ((h α).1 b).2 c
          exact ⟨(a, b), by simp only at ha ⊢; rw [ha]⟩
      have hp : w369767 fun o => (act α (A o α) (X o α), X o α) :=
        v477383.w723595 (v477383.w546029 (Equiv.ofBijective _ hg)) _ (w512847 α)
      exact v477383.w723595 (v477383.w668252 (Γ := Γ α) (Φ := Δ α)) _ hp
    have w257231 : ∀ α, w704569 (fun o => A o α) (Z α) := fun α ω ω' he => congrArg Prod.fst he
    have w719332 : ∀ α, w704569 (fun o => X o α) (Z α) := fun α ω ω' he => congrArg Prod.snd he
    have w508931 : ∀ α, w704569 (fun o => act α (A o α) (X o α)) (Z α) := fun α ω ω' he => by
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      simp only [w508491] at h1 h2
      simp only [h1, h2]
    have hu : ∀ α, (F α).Y (fun o => A o α) ∈ w816920 w.A (Z α) := fun α =>
      ⟨w648824.w662499.w858294 (w257231 α) ((F α).fix _ (hA α)), (F α).mean _ (hA α)⟩
    have w573381 : ∀ α, (G α).Y (fun o => X o α) ∈ w816920 w.A (Z α) := fun α =>
      ⟨w648824.w662499.w858294 (w719332 α) ((G α).fix _ (hX α)), (G α).mean _ (hX α)⟩
    have hu' : ∀ α, (F α).Y (fun o => act α (A o α) (X o α)) ∈ w816920 w.A (Z α) := fun α =>
      ⟨w648824.w662499.w858294 (w508931 α) ((F α).fix _ (hM α)), (F α).mean _ (hM α)⟩
    have hN : ∀ α, ∀ y ∈ w816920 w.A (Z α), w521195 y ∧ v050344 (Z α) y := fun α y hy =>
      ⟨w518011 hy.2, hy.1⟩
    have hI : Indep (fun ω α => Z α ω) (fun _ : w131897 => ()) := v724198.w873154 (Loc.v361912 w418712.1)
    have hC : ∀ α, w848504 (w816920 w.A (Z α)) := fun α => w471628 w.A (Z α)
    have hr1 := (w890687 (W := w.A.tow058570) w418712 hI hC hN hu w573381 (w648824.w662499.w918122 (w := w) _)
      (w648824.w662499.w918122 (w := w) _)).2.2.2
    have w367731 := (w890687 (W := w.A.tow058570) w418712 hI hC hN hu' w573381 (w648824.w662499.w918122 (w := w) _)
      (w648824.w662499.w918122 (w := w) _)).2.2.2
    have hd := (w890687 (W := w.A.tow058570) w418712 hI hC hN
      (x := fun α => (F α).Y (fun o => A o α) ⊞₂ (G α).Y (fun o => X o α))
      (x' := fun α => (F α).Y (fun o => act α (A o α) (X o α)) ⊞₂ (G α).Y (fun o => X o α))
      (fun α => (hC α).box _ (hu α) _ (w573381 α)) (fun α => (hC α).box _ (hu' α) _ (w573381 α))
      (w648824.w662499.w918122 (w := w) _) (w648824.w662499.w918122 (w := w) _)).2.1
    simp only [w360789, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero] at hd
    show dist ((w381257 Finset.univ fun α => (F α).Y fun o => A o α) ⊞₂
        (w381257 Finset.univ fun α => (G α).Y fun o => X o α))
      ((w381257 Finset.univ fun α => (F α).Y fun o => act α (A o α) (X o α)) ⊞₂
        (w381257 Finset.univ fun α => (G α).Y fun o => X o α)) ≤ Real.sqrt (∑ α, δ α ^ 2)
    rw [hr1, w367731]
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    rw [hd]
    refine Finset.sum_le_sum fun (α : σ) _ => ?_
    have h1 := (h α).2 (fun o => A o α) (fun o => X o α) (w512847 α)
    exact pow_le_pow_left₀ dist_nonneg h1 2

end w920300.v477383.w465896
