module
public import P.M03453
public import P.M78812
public import P.M63204
public import P.M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w045481

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017}

theorem w032685 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y y' : w889322 w Δ}
    {δ : ℝ} (h : Le act ξ y δ) (hy : y.Y = y'.Y) : Le act ξ y' δ :=
  ⟨h.1, fun A X w611673 => by rw [← hy]; exact h.2 A X w611673⟩

theorem w955502 {σ : Type} {P q Q : ℕ} [NeZero q] [NeZero Q] (a : σ → ZMod P) (X : σ → ZMod q)
    (B : σ → ZMod Q) (w071167 : q ≤ Q) (h : ∀ α, (B α).val + (X α).val < Q) :
    (fun α => w961946 a (w961946 B X) α - (((B α).val : ℕ) : ZMod P)) = w961946 a X := by
  funext α
  have hX : (X α).val < Q := lt_of_lt_of_le (ZMod.val_lt (X α)) w071167
  have w573381 : ((((X α).val : ℕ) : ZMod Q)).val = (X α).val := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hX]
  have hsum : (B α + (((X α).val : ℕ) : ZMod Q)).val = (B α).val + (X α).val := by
    rw [ZMod.val_add_of_lt (by rw [w573381]; exact h α), w573381]
  simp only [w961946]
  rw [hsum]
  push_cast
  ring

theorem w798091 {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] :
    v527728 (fun V : (σ → ZMod q) × (σ → ZMod Q) => (w961946 V.2 V.1 : σ → ZMod Q)) := by
  intro c
  let e : {V : (σ → ZMod q) × (σ → ZMod Q) // w961946 V.2 V.1 = c} ≃ (σ → ZMod q) :=
    { toFun := fun V => V.1.1
      invFun := fun X => ⟨(X, fun α => c α - (((X α).val : ℕ) : ZMod Q)), by
        funext α
        simp [w961946]⟩
      left_inv := by
        rintro ⟨⟨X, B⟩, hV⟩
        subst hV
        exact Subtype.ext (Prod.ext rfl (funext fun α => by simp [w961946]))
      right_inv := fun X => rfl }
  have hc : Nat.card {V : (σ → ZMod q) × (σ → ZMod Q) // w961946 V.2 V.1 = c} = Fintype.card (σ → ZMod q) :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  rw [hc, Fintype.card_prod]

theorem w186533 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : ℕ} [NeZero Q] (α : σ)
    (T : Finset (ZMod Q)) :
    (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q = T.card * Fintype.card (σ → ZMod Q) := by
  have w181343 : (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) =
      Fintype.piFinset (fun β => if β = α then T else Finset.univ) := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hB β
      split_ifs with hβ
      · subst hβ
        exact hB
      · exact Finset.mem_univ _
    · intro hB
      simpa using hB α
  rw [w181343, Fintype.card_piFinset, Fintype.card_pi,
    Fintype.prod_eq_mul_prod_compl α, Fintype.prod_eq_mul_prod_compl α]
  have h1 : ∏ x ∈ ({α}ᶜ : Finset σ), (if x = α then T else Finset.univ).card =
      ∏ x ∈ ({α}ᶜ : Finset σ), Fintype.card (ZMod Q) := by
    refine Finset.prod_congr rfl fun β hβ => ?_
    have hβα : β ≠ α := by simpa using hβ
    simp [hβα]
  rw [h1]
  simp only [ZMod.card, eq_self_iff_true, ↓reduceIte]
  ring

theorem w741048 {Q q : ℕ} [NeZero Q] (w071167 : q ≤ Q) :
    (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card ≤ q := by
  calc (Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).card
      = ((Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val).image ZMod.val).card :=
        (Finset.card_image_of_injective _ (ZMod.val_injective Q)).symm
    _ ≤ (Finset.Ico (Q - q) Q).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        exact Finset.mem_Ico.2 ⟨hb, ZMod.val_lt b⟩
    _ = q := by
        rw [Nat.card_Ico]
        omega

theorem w043525 {σ : Type} [Fintype σ] [DecidableEq σ] {q Q : ℕ} [NeZero q] [NeZero Q] (w071167 : q ≤ Q) :
    (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card * Q ≤
      Fintype.card σ * q * Fintype.card ((σ → ZMod q) × (σ → ZMod Q)) := by
  set T : Finset (ZMod Q) := Finset.univ.filter fun b : ZMod Q => Q - q ≤ b.val with hT
  have hsub : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val) ⊆
      Finset.univ.biUnion fun α => (Finset.univ : Finset (σ → ZMod q)) ×ˢ
        (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T) := by
    intro V hV
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
    obtain ⟨α, hα⟩ := hV
    have hlt := ZMod.val_lt (V.1 α)
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, hT]
    exact ⟨α, by omega⟩
  have hcard : (Finset.univ.filter fun V : (σ → ZMod q) × (σ → ZMod Q) => ∃ α, Q ≤ (V.2 α).val + (V.1 α).val).card ≤
      ∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.card_product, Finset.card_univ]
  have key : ∀ α, (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q ≤ q * Fintype.card (σ → ZMod Q) := by
    intro α
    rw [w186533]
    exact Nat.mul_le_mul_right _ (w741048 w071167)
  calc _ ≤ (∑ α : σ, Fintype.card (σ → ZMod q) * (Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card) * Q :=
        Nat.mul_le_mul_right _ hcard
    _ = ∑ α : σ, Fintype.card (σ → ZMod q) * ((Finset.univ.filter fun B : σ → ZMod Q => B α ∈ T).card * Q) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ => by ring
    _ ≤ ∑ _α : σ, Fintype.card (σ → ZMod q) * (q * Fintype.card (σ → ZMod Q)) :=
        Finset.sum_le_sum fun α _ => Nat.mul_le_mul_left _ (key α)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]
        ring

open Classical in
theorem w358519 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act act' : Γ → Δ → Γ) (w757149 : Finset Δ)
    (h : ∀ a d, d ∉ w757149 → act' a d = act a d) :
    (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card ≤ Fintype.card Γ * w757149.card := by
  calc (Finset.univ.filter fun p : Γ × Δ => act' p.1 p.2 ≠ act p.1 p.2).card
      ≤ ((Finset.univ : Finset Γ) ×ˢ w757149).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and]
        by_contra hd
        exact hp (h p.1 p.2 hd)
    _ = Fintype.card Γ * w757149.card := by rw [Finset.card_product, Finset.card_univ]

theorem w268828 {sc : w816080} (hT : w648824.w841544 sc) : 2 * w648824.v670591 sc 1 ≤ w648824.v670591 sc 5 := by
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have hsplit : w648824.v670591 sc 5 = sc.T ^ ((80 : ℝ) / 243) * w648824.v670591 sc 1 := by
    simp only [w648824.v670591]
    rw [← Real.rpow_add w404670]
    congr 1
    norm_num
  have h2 : (2 : ℝ) ≤ sc.T ^ ((80 : ℝ) / 243) := by
    have w462571 : (sc.T ^ ((80 : ℝ) / 243)) ^ (243 : ℕ) = sc.T ^ (80 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le, ← Real.rpow_natCast]
      norm_num
    have w619423 : (2 : ℝ) ^ (243 : ℕ) ≤ sc.T ^ (80 : ℕ) :=
      le_trans (le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 243)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 243 ≤ 5000))) hT.1) (le_self_pow₀ w857782 (by norm_num))
    rw [← w462571] at w619423
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) w619423
  have he : 0 ≤ w648824.v670591 sc 1 := by
    simp only [w648824.v670591]
    positivity
  rw [hsplit]
  nlinarith

end w920300.v468098.w045481

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w557038 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η Θ : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ} {σ : Type}
    [Fintype σ] [DecidableEq σ] {Q Q₂ q₂ : ℕ} [NeZero Q] [NeZero Q₂] [NeZero q₂] {g : σ → w189047}
    {ξ : w889322 w (w502244.Box fun _ : σ => Q)} {δ δ' S Λ e : ℝ},
    w502244.w579524 c Θ sc h η (Fintype.card σ) → w502244.w332475 w sc h η m k₀ k₁ lo U zc → (∀ α, (g α).v364617 m k₀ k₁) →
    zc ≤ Real.log q₂ → (q₂ : ℝ) * sc.T ^ 10 ≤ Q₂ → lo ≤ Real.log Q₂ → Real.log Q₂ ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) → 0 ≤ e → 0 ≤ Λ →
    (∀ J : ∀ α, w.w514595 sc Q₂ ((g α).w321324 h η), Le w961946 ξ (w889322.v361912 fun α => (J α).tow223076.tow889322) δ) →
    Le (fun a d => w961946 a (-d)) ξ (w889322.w780036 1 : w889322 w (w502244.Box fun _ : σ => Q₂)) δ' → v974137 ξ S Λ e →
    ∀ ζ : ∀ α, w551197 w sc q₂ ((g α).w321324 h η), (∀ α, w648824.w464626 (ζ α)) →
      Le w961946 ξ (w889322.v361912 fun α => (ζ α).tow889322)
        (δ + δ' + C * (e + Λ * w883580.w001460 (Fintype.card σ * sc.T ^ (-10 : ℝ)) S) +
          C * w648824.v670591 sc 5 * Real.sqrt (Fintype.card σ))

theorem w540196 : w557038 := by
  refine ⟨0, 1, ?_⟩
  intro w sc h η Θ m k₀ k₁ lo U zc σ _ _ Q Q₂ q₂ _ _ _ g ξ δ δ' S Λ e w556666 hSup hg _ w071167 hlo hLU hUT _ _ w513829 hP
    hM ζ hζ
  have hT := w556666.w350050
  have hσ := w556666.w219237
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w957931 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ w857782
  have w561897 : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg w404670.le]
    norm_cast
  have w423175 : q₂ ≤ Q₂ := by
    have hle : (q₂ : ℝ) ≤ Q₂ := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) w957931) w071167
    exact_mod_cast hle
  have w869645 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLU.trans hUT
  let J : ∀ α, w.w514595 sc Q₂ ((g α).w321324 h η) := fun α =>
    Classical.choice ((hSup (g α) (hg α)).1 Q₂ hlo hLU)
  let R := w690944 1 (fun _ : σ => q₂) (w889322.v361912 fun α => (J α).tow223076.tow889322)
  have hf : v527728 (fun V : (w502244.Box fun _ : σ => q₂) × (w502244.Box fun _ : σ => Q₂) =>
      (w961946 V.2 V.1 : w502244.Box fun _ : σ => Q₂)) := w045481.w798091
  have h1 := w045481.w032685 (y' := R)
    (v455543 (w854150 (w513829 J) hf)
      (v477383.v663963 Prod.snd v477383.w650351 (w889322.w780036 1 : w889322 w (w502244.Box fun _ : σ => Q₂)))) rfl
  have w707145 : ∀ Z : w131897 → w502244.Box (fun _ : σ => Q₂),
      w851296 w.A.tow058570 (fun o => (Equiv.neg (w502244.Box fun _ : σ => Q₂)) (Z o)) = w851296 w.A.tow058570 Z := by
    intro Z
    refine w715882 (fun o o' w882716 => ?_) (fun o o' w882716 => ?_)
    · rw [w882716]
    · exact (Equiv.neg (w502244.Box fun _ : σ => Q₂)).injective w882716
  have h2 := w045481.w032685 (y' := R)
    (v455543 (w854150 (w854150 hP (v477383.w546029 (Equiv.neg (w502244.Box fun _ : σ => Q₂))))
      (v477383.w650351 (Φ := w502244.Box fun _ : σ => q₂)))
      (v477383.v663963 _ hf (w889322.v361912 fun α => (J α).tow223076.tow889322))) (by
        funext V
        simp only [R, v477383.add, w889322.w883630, v477383.v663963, w889322.v663963, w889322.w780036, w690944, w707145]
        exact w903466.w661912 _ _)
  let back : (w502244.Box fun _ : σ => Q) → (w502244.Box fun _ : σ => q₂) × (w502244.Box fun _ : σ => Q₂) →
      w502244.Box fun _ : σ => Q := fun a V α => a α - (((V.2 α).val : ℕ) : ZMod Q)
  have h2' := w842262 (act' := back) h2
    (fun a V => by funext α; simp [back, w961946])
    (fun a V => by funext α; simp [back, w961946])
  have h3 := w172352 h1 h2'
  set w757149 : Finset ((σ → ZMod q₂) × (σ → ZMod Q₂)) :=
    Finset.univ.filter fun V => ∃ α, Q₂ ≤ (V.2 α).val + (V.1 α).val with w373821
  have w725415 := w045481.w358519 (Γ := w502244.Box fun _ : σ => Q)
    (fun a V => back (w961946 a (w961946 V.2 V.1)) V) (fun a V => w961946 a V.1) w757149
    (fun a V hV => by
      simp only [w373821, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_le] at hV
      exact (w045481.w955502 a V.1 V.2 w423175 hV).symm)
  have hM' : (Fintype.card σ : ℝ) ≤ sc.T ^ 10 := by
    calc (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hσ
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
      _ ≤ sc.T ^ 10 := le_self_pow₀ w857782 (by norm_num)
  have hτ1 : (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    rw [w561897, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hM'
  have w069565 := w045481.w043525 (σ := σ) w423175
  have w307765 : (0 : ℝ) < Q₂ := by exact_mod_cast NeZero.pos Q₂
  have w801041 : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * Q₂ := by
    rw [w561897, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact w071167
  have w651969 : (w757149.card : ℝ) ≤
      Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
    have hw : (w757149.card : ℝ) * Q₂ ≤ Fintype.card σ * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
      exact_mod_cast w069565
    refine le_of_mul_le_mul_right (hw.trans ?_) w307765
    calc (Fintype.card σ : ℝ) * q₂ * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))
        ≤ Fintype.card σ * (sc.T ^ (-10 : ℝ) * Q₂) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂)) := by
          gcongr
      _ = _ := by ring
  have h4 := w629013 h3 (act' := fun (a : w502244.Box fun _ : σ => Q)
      (V : (w502244.Box fun _ : σ => q₂) × (w502244.Box fun _ : σ => Q₂)) => w961946 a V.1)
    (τ := (Fintype.card σ : ℝ) * sc.T ^ (-10 : ℝ))
    (fun V => ⟨fun a b hab => funext fun α => by simpa [w961946] using congrFun hab α,
      fun b => ⟨fun α => b α - (((V.1 α).val : ℕ) : ZMod Q), funext fun α => by simp [w961946]⟩⟩)
    (by positivity) hτ1 (by
      refine le_trans (Nat.cast_le.2 w725415) ?_
      rw [Nat.cast_mul]
      calc (Fintype.card (w502244.Box fun _ : σ => Q) : ℝ) * w757149.card
          ≤ Fintype.card (w502244.Box fun _ : σ => Q) *
              (Fintype.card σ * sc.T ^ (-10 : ℝ) * Fintype.card ((σ → ZMod q₂) × (σ → ZMod Q₂))) := by
            gcongr
        _ = _ := by ring) hM
  have h5 := w892136 (w643525 := w961946) (fun a p => rfl) h4
  have w911673 := w958393 h5 (w648824.w215428 (qs := fun _ : σ => q₂) (Qs := fun _ : σ => Q₂)
    (as := fun α => (g α).w321324 h η) (fun _ => w071167) (fun _ => w869645) hT hσ J hζ)
  refine w879698 w911673 ?_
  have w032394 := mul_le_mul_of_nonneg_right (w045481.w268828 hT)
    (Real.sqrt_nonneg (Fintype.card σ : ℝ))
  linarith

end w920300.v468098
