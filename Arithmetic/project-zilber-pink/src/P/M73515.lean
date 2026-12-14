module
public import P.M97227
public import P.M52545
public import P.M08145
public import P.M69302

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w558038
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

section w267191

variable {K : Type} [Field K] (W : w058570 K) {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j}

theorem w274297 [DecidableEq ι] (hK : ∃ α : K, α ≠ 0 ∧ α ≠ 1) (w512847 : w380137 Z) (hL : ∀ j, Loc (Z j)) {ι' : Type}
    [Fintype ι'] (f : ι' → ι) (u : ι' → ℝ≥0) (t : ι → ℝ≥0)
    (h : ∀ j, ∑ i ∈ Finset.univ.filter (fun i => f i = j), u i = t j) :
    w392675 W (fun i => Z (f i)) u = w392675 W Z t := by
  classical
  obtain ⟨c⟩ := w483252 hK W
  obtain ⟨𝒦, w209780, hmem⟩ := w177003 W c w512847 hL
  rw [← w124370 W c (fun i => hL (f i)), ← w124370 W c hL]
  congr 1
  refine w209780.ext (w883580.w298875 w209780 _ fun i => w209780.smul _ _ (hmem (f i)))
    (w883580.w298875 w209780 _ fun j => w209780.smul _ _ (hmem j)) fun z hz => ?_
  rw [w634177 c.W' w209780 (fun i => hmem (f i)) hz, w634177 c.W' w209780 hmem hz,
    ← Finset.sum_fiberwise Finset.univ f (fun i => (u i : ℝ) * w530770 z (w851296 c.W' (Z (f i))))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h j, NNReal.coe_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

end w267191

def w943621 (κ A B : Type) : κ ⊕ κ → Type := Sum.elim (fun _ => A) (fun _ => B)

instance w943621.v791191 (κ A B : Type) [Fintype A] [Fintype B] : ∀ j, Fintype (w943621 κ A B j)
  | .inl _ => ‹Fintype A›
  | .inr _ => ‹Fintype B›

def w054149 {κ A B C : Type} (e : C ≃ A × B) : ∀ j : κ ⊕ κ, (κ → C) → w943621 κ A B j
  | .inl α, x => (e (x α)).1
  | .inr α, x => (e (x α)).2

def w050890 {κ A B C : Type} (e : C ≃ A × B) : (κ → C) ≃ ∀ j, w943621 κ A B j where
  toFun x j := w054149 e j x
  invFun y α := e.symm (y (.inl α), y (.inr α))
  left_inv x := funext fun α => by simp [w054149]
  right_inv y := funext fun j => by cases j <;> simp [w054149]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w025811 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {k : w328301} {w554734 w628812 : w036615}
    (hk : ∀ γ, w205776 k (X γ) = w367733 w X pos W γ) (w074345 : ∀ α, w205776 k (W α) = W α)
    (hBX : w554734.Is (fun o α => X (pos α) o)) (w739831 : w628812.Is (fun o α => W α o))
    (w063057 : w628812.w490609 (fun o γ => X γ o))
    (w617189 : w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    ∃ C : (w.A.res p.1.P).M.F, w747547 w p W C ∧ w392675 (w.A.res p.1.P) (fun α => w487558 p (W α)) t ⊞₂ C = w628812.top (w.A.res p.1.P) ∧
      w225675 (w628812.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        w530770 (w628812.top (w.A.res p.1.P)) C := by
  classical
  have hK : ∃ x : w637941 p.1.P, x ≠ 0 ∧ x ≠ 1 := by
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (w637941 p.1.P))
    exact ⟨x, fun h => hx (by simp [h]), fun h => hx (by simp [h])⟩
  obtain ⟨R, _, e, he⟩ := w460478.w531099 (w.v072991 1) p.1.ι (N := ω) hG.dvd
  haveI : Finite (𝓞 L ⧸ RingHom.ker p.1.ι) :=
    Finite.of_injective (fun y => e.symm (y, (e 0).2)) fun y y' h => by simpa using h
  letI : Fintype (𝓞 L ⧸ RingHom.ker p.1.ι) := Fintype.ofFinite _
  set Z : ∀ j : κ ⊕ κ, w131897 → w943621 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R j :=
    fun j o => w054149 e j (fun α => W α o) with w508491
  have w527015 : w369767 (fun o α => W α o) := w063112.w949131 hG.w650407
  have w336062 : w369767 (fun o j => Z j o) := w063112.w523873 w527015 (w050890 e)
  obtain ⟨w886162, w222497⟩ := w834876.1 w336062
  have hL : ∀ j, Loc (Z j) := fun j => (w886162 j).1
  set M := w.A.res p.1.P
  have htop : w628812.top M = w392675 M Z 1 := by
    have h1 : w628812.top M = w851296 M (fun o α => W α o) := by
      unfold w036615.top w851296
      rw [w739831]
    rw [h1, w231015 M w222497 hL]
    refine w715882 (fun o o' h => ?_) (fun o o' h => ?_)
    · exact (w050890 e).injective h
    · exact congrArg (w050890 e) h
  have w005232 : ∀ α o, w487558 p (W α) o = RingHom.kerLift p.1.ι (Z (.inl α) o) := by
    intro α o
    simp [w487558, Z, w054149, he, RingHom.kerLift_mk]
  have hA : w392675 M (fun α => w487558 p (W α)) t = w392675 M Z (Sum.elim t 0) := by
    have h1 : w392675 M (fun α => w487558 p (W α)) t = w392675 M (fun α => Z (.inl α)) t := by
      unfold w392675
      congr 1
      funext α
      congr 1
      refine w715882 (fun o o' h => ?_) (fun o o' h => ?_)
      · beta_reduce at h ⊢
        rw [w005232, w005232, h]
      · beta_reduce at h ⊢
        exact RingHom.kerLift_injective _ (by rw [← w005232, ← w005232, h])
    rw [h1]
    refine w274297 M hK w222497 hL Sum.inl t _ fun j => ?_
    cases j with
    | inl β => simp [Finset.filter_eq']
    | inr β => simp
  set s : κ ⊕ κ → ℝ≥0 := Sum.elim (fun α => 1 - t α) 1 with hs
  have hsum : Sum.elim t 0 + s = 1 := by
    funext j
    cases j with
    | inl β => simp [hs, add_tsub_cancel_of_le (ht β)]
    | inr β => simp [hs]
  set w977435 := Fintype.equivFin (κ ⊕ κ)
  refine ⟨w392675 M Z s, ?_, ?_, ?_⟩
  · refine ⟨Fintype.card (κ ⊕ κ), fun i => w943621 κ (𝓞 L ⧸ RingHom.ker p.1.ι) R (w977435.symm i),
      fun i x => w054149 e (w977435.symm i) x, fun i => s (w977435.symm i), ?_⟩
    show w392675 M Z s = w392675 M (fun i => Z (w977435.symm i)) (fun i => s (w977435.symm i))
    refine (w274297 M hK w222497 hL w977435.symm _ s fun j => ?_).symm
    have hf : Finset.univ.filter (fun i => w977435.symm i = j) = {w977435 j} := by
      ext i
      simp [Equiv.symm_apply_eq]
    rw [hf, Finset.sum_singleton, Equiv.symm_apply_apply]
  · rw [hA, htop, ← w794198 M hK w222497 hL, hsum]
  · rw [htop, ← w903466.w206583, w366109 M hK w222497 hL, w366109 M hK w222497 hL]
    have hH : ∀ α, H (Z (.inl α)) = Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) := by
      intro α
      rw [(w886162 (.inl α)).H, Nat.card_eq_fintype_card]
      rfl
    have hc : ∀ α, ((1 - t α : ℝ≥0) : ℝ) = 1 - t α := fun α => by
      rw [NNReal.coe_sub (ht α), NNReal.coe_one]
    simp only [Fintype.sum_sum_type, Pi.one_apply, NNReal.coe_one, one_mul, hs, Sum.elim_inl, Sum.elim_inr, hc,
      hH, sub_mul, Finset.sum_sub_distrib]
    linarith

end w883580.Field.v690086.w993584.w198344.w558038
