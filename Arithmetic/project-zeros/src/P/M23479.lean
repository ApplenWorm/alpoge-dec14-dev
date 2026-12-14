module

public import P.M27969
public import P.M63204
public import P.M00916
public import P.M16091

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w644814

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w547256 {Γ : Type} [Fintype Γ] {ξ w005195 : w889322 w Γ} (h : ∀ X, ξ.Y X = w005195.Y X) : ξ = w005195 := by
  obtain ⟨Y, _, _, _⟩ := ξ
  obtain ⟨Y', _, _, _⟩ := w005195
  obtain rfl : Y = Y' := funext h
  rfl

theorem w009992 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] (ρ : ℝ≥0) (φ : Γ → Θ) (ξ : w889322 w Γ) :
    w062687 ρ φ ξ = add ξ (w062687 ρ φ (v665726 : w889322 w Γ)) :=
  w547256 fun X => by
    show ξ.Y X ⊞₂ ρ • w851296 w.A.tow058570 (fun o => φ (X o)) =
      ξ.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ ρ • w851296 w.A.tow058570 (fun o => φ (X o)))
    rw [w903466.w305512]

theorem w555163 {Γ Δ Θ w223361 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype w223361] {act : Γ → Δ → Γ}
    {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → w223361)
    (b : w223361 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (w062687 ρ φ ξ) (w062687 ρ ψ y) δ := by
  rw [w009992 ρ φ ξ, w009992 ρ ψ y]
  have h' := v637389 h (w461069 h.1 ρ φ ψ b hb hφ)
  rwa [add_zero] at h'

theorem w932756 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => w961946 a d := by
  have e : (fun a : (∀ α, ZMod (Q α)) => w961946 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := rfl
  rw [e]
  exact (Equiv.addRight fun α => ((d α).val : ZMod (Q α))).bijective

theorem w610821 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : α × β => (s p.1, p.2 + k p.1) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h1
    exact Prod.ext rfl (add_right_cancel h2)
  · rintro ⟨a, b⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(a₀, b - k a₀), by simp⟩

theorem w426574 {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : β × α => (p.1 + k p.2, s p.2) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h2
    exact Prod.ext (add_right_cancel h1) rfl
  · rintro ⟨b, a⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(b - k a₀, a₀), by simp⟩

theorem w368566 {n : ℕ} [NeZero n] (x : ZMod n) (d : ℕ) (h : x.val + d < n) :
    (x + (d : ZMod n)).val = x.val + d := by
  have hd : d < n := by omega
  have w573381 : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt hd
  rw [ZMod.val_add_of_lt (by rw [w573381]; exact h), w573381]

theorem w544846 {Γ' Γ Δ : Type} [Fintype Γ'] [Fintype Γ] [Fintype Δ] (e : Γ' ≃ Γ)
    {f : Γ → Δ} (hf : v527728 f) : v527728 fun a => f (e a) := by
  intro c
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem w550379 {σ Γ' Δ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ'] [Fintype Δ'] [DecidableEq Γ'] {q q₁ : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] {y : w889322 w (∀ α, ZMod (q α))} {η : w889322 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) {f : Γ' → ∀ α, ZMod (q α)} (hf : v527728 f)
    {g : Δ' → ∀ α, ZMod (q₁ α)} (hg : v527728 g) {act' w571161 : Γ' → Δ' → Γ'}
    (h' : ∀ d, Function.Bijective fun a => act' a d) (h'' : ∀ d, Function.Bijective fun a => w571161 a d)
    (hcomm : ∀ a d, f (act' a d) = w961946 (f a) (g d)) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ' × Δ' => w571161 p.1 p.2 ≠ act' p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ' * Fintype.card Δ')) :
    Le w571161 (v477383.v663963 f hf y) (v477383.v663963 g hg η) (δ + e + Λ * w001460 τ S) := by
  have h1 := w854150 h hg
  have h2 := w051597.w396166 h1 hf h' hcomm
  exact w629013 h2 h'' w242663 hτ₁ (by convert hτ) (w892367 hf w245098)

section w200342

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def w451437 (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((w961946 d.2 d.1 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((w961946 x d.1 α).val : ZMod (q α))

def w246386 (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) :
    (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (w961946 a.1 d.1, a.2 + w451437 d a.1)

def w214162 (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((w961946 d.1 d.2 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((w961946 x d.2 α).val : ZMod (q α))

def w539249 (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) :
    (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (a.1 + w214162 d a.2, w961946 a.2 d.2)

theorem w390171 :
    v527728 fun v : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w961946 v.2 v.1 :=
  w544846 (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))
    w650351

theorem w806668 :
    v527728 fun v : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => w961946 v.1 v.2 :=
  w544846 ((Equiv.prodComm _ _).trans
    (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))) w650351

set_option maxHeartbeats 800000 in
theorem w353842 {y : w889322 w (∀ α, ZMod (q α))} {η : w889322 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le (fun (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
        (w961946 a.1 d.1, w961946 a.2 d.2))
      (w690944 1 q' y) (w690944 1 q₁' η) (δ + e + Λ * w001460 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w246386 a d :=
    fun d => w610821 (w932756 d.1) (w451437 d)
  have w549568 : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => (w961946 a.1 d.1, w961946 a.2 d.2) :=
    fun d => (w932756 d.1).prodMap (w932756 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))), w961946 (w246386 a d).2 (w246386 a d).1 = w961946 (w961946 a.2 a.1) (w961946 d.2 d.1) := by
    intro a d
    funext α
    simp only [w246386, w451437, w961946, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      (w961946 p.1.1 p.2.1, w961946 p.1.2 p.2.2) ≠ w246386 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext rfl (funext fun α => ?_)
      simp only [w246386, w451437, w961946, Pi.add_apply]
      rw [w368566 _ _ (hno α).2, w368566 _ _ (hno α).1]
      push_cast
      ring)
  have hc := w550379 h w245098 (w390171 (q := q) (q' := q')) (w390171 (q := q₁) (q' := q₁')) hb' w549568 hcomm
    w242663 hτ₁ hsub
  rw [show w690944 1 q' y = w062687 1 Prod.snd (v477383.v663963 _ (w390171 (q := q) (q' := q')) y) from
      w547256 fun _ => rfl,
    show w690944 1 q₁' η = w062687 1 Prod.snd (v477383.v663963 _ (w390171 (q := q₁) (q' := q₁')) η) from
      w547256 fun _ => rfl]
  exact w555163 hc 1 Prod.snd Prod.snd (fun e a => w961946 a e) (fun e => (w932756 e).1) fun _ _ => rfl

theorem w471901 {y : w889322 w (∀ α, ZMod (q α))} {η : w889322 w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le w961946 (v243971 1 q' y) (v243971 1 q₁' η) (δ + e + Λ * w001460 τ S) :=
  w452072 (fun d => w932756 d) (fun _ _ => rfl) (w353842 h w245098 w242663 hτ₁ hτ)

set_option maxHeartbeats 800000 in
theorem w332135 (θ : ℝ≥0) {y : w889322 w (∀ α, ZMod (q α))} {η : w889322 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (w961946 a.1 d.1, w961946 a.2 d.2))
      (v815277 2 Prod.fst Prod.snd (w607383 θ q' y)) (v815277 2 Prod.fst Prod.snd (w607383 θ q₁' η))
      (δ + e + Λ * w001460 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => w539249 a d :=
    fun d => w426574 (w932756 d.2) (w214162 d)
  have w549568 : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (w961946 a.1 d.1, w961946 a.2 d.2) :=
    fun d => (w932756 d.1).prodMap (w932756 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))), w961946 (w539249 a d).1 (w539249 a d).2 = w961946 (w961946 a.1 a.2) (w961946 d.1 d.2) := by
    intro a d
    funext α
    simp only [w539249, w214162, w961946, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) × ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      (w961946 p.1.1 p.2.1, w961946 p.1.2 p.2.2) ≠ w539249 p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) * Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext (funext fun α => ?_) rfl
      simp only [w539249, w214162, w961946, Pi.add_apply]
      rw [w368566 _ _ (hno α).2, w368566 _ _ (hno α).1]
      push_cast
      ring)
  have hc := w550379 h w245098 (w806668 (q := q) (q' := q')) (w806668 (q := q₁) (q' := q₁')) hb' w549568 hcomm
    w242663 hτ₁ hsub
  rw [show w607383 θ q' y = w062687 θ Prod.snd (v477383.v663963 _ (w806668 (q := q) (q' := q')) y) from
      w547256 fun _ => rfl,
    show w607383 θ q₁' η = w062687 θ Prod.snd (v477383.v663963 _ (w806668 (q := q₁) (q' := q₁')) η) from
      w547256 fun _ => rfl]
  have hb : ∀ {Q Q₁ : σ → ℕ} (e : ∀ α, ZMod (Q₁ α)), Function.Injective fun a : (∀ α, ZMod (Q α)) => w961946 a e :=
    fun e => (w932756 e).1
  have h1 := w555163 hc θ Prod.snd Prod.snd (fun e a => w961946 a e) hb fun _ _ => rfl
  have h2 := w555163 h1 2 Prod.fst Prod.fst (fun e a => w961946 a e) hb fun _ _ => rfl
  have h3 := w555163 h2 2 Prod.snd Prod.snd (fun e a => w961946 a e) hb fun _ _ => rfl
  exact w920738 h3 2

theorem w052018 (θ : ℝ≥0) {y : w889322 w (∀ α, ZMod (q α))} {η : w889322 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le w961946 (w792382 θ q' y) (w792382 θ q₁' η) (δ + e + Λ * w001460 τ S) :=
  w452072 (fun d => w932756 d) (fun _ _ => rfl) (w332135 θ h w245098 w242663 hτ₁ hτ)

theorem w855321 (θ : ℝ≥0) {y : w889322 w (∀ α, ZMod (q α))} {η : w889322 w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le w961946 y η δ) (w245098 : v974137 y S Λ e) (w242663 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (w961946 a.1 d.1, w961946 a.2 d.2))
      (w648824.w581646 θ q' y) (w648824.w581646 θ q₁' η) (δ + e + Λ * w001460 τ S) :=
  w920738 (w555163 (w332135 θ h w245098 w242663 hτ₁ hτ) θ Prod.fst Prod.fst (fun e a => w961946 a e)
    (fun e => (w932756 e).1) fun _ _ => rfl) θ

end w200342

end w920300.w648824.w644814
