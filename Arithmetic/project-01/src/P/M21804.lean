module
public import P.M53833

noncomputable section
namespace w439130.w611278.w561494
open Dual

namespace v922250

variable {F Φ Ω : Type} [Field F] [Algebra w687479 F] [Field Φ] [Algebra w687479 Φ] [Field Ω] [Algebra w687479 Ω] {g : ℕ}

theorem w097526 {K : Type} [Field K] [Algebra w687479 K] {n : ℕ} (u ψ : K) (y : Fin n → K) :
    v489398 w687479 (u * ψ) y = u • v489398 w687479 ψ y :=
  mul_smul _ _ _

theorem w152410 (hB : w135282) {K : Type} [Field K] [Algebra w687479 K] {n : ℕ} {ψ : K} {y : Fin n → K}
    (hy : AlgebraicIndependent w687479 y) (hψ : ψ ≠ 0) : v489398 w687479 ψ y ≠ 0 := by
  rw [← mul_one ψ, w097526]
  exact smul_ne_zero hψ ((hB w687479 K n y).2.1.1 hy)

theorem w096168 (hM : w340221) (l : Φ →ₐ[w687479] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ}
    (h : v489398 w687479 ψ₁ y₁ = v489398 w687479 ψ₂ y₂) : v489398 w687479 (l ψ₁) (l ∘ y₁) = v489398 w687479 (l ψ₂) (l ∘ y₂) := by
  have h0 : ∑ j, v489398 w687479 ((![ψ₁, -ψ₂] : Fin 2 → Φ) j) ((![y₁, y₂] : Fin 2 → Fin n → Φ) j) = 0 := by
    rw [Fin.sum_univ_two]
    change v489398 w687479 ψ₁ y₁ + v489398 w687479 (-ψ₂) y₂ = 0
    rw [h]
    unfold v489398
    rw [neg_smul, add_neg_cancel]
  have := (hM w687479 Φ w687479 Ω (RingHom.id w687479) (l : Φ →+* Ω) n 2 ![ψ₁, -ψ₂] ![y₁, y₂]
    (RingHom.ext fun c => by simp)).1 h0
  rw [Fin.sum_univ_two] at this
  change v489398 w687479 (l ψ₁) (l ∘ y₁) + v489398 w687479 (l (-ψ₂)) (l ∘ y₂) = 0 at this
  unfold v489398 at this ⊢
  rwa [map_neg, neg_smul, add_neg_eq_zero] at this

theorem w732128 (hM : w340221) (l : Φ →ₐ[w687479] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ} (c : w687479)
    (h : v489398 w687479 ψ₁ y₁ = v489398 w687479 (algebraMap w687479 Φ c * ψ₂) y₂) :
    v489398 w687479 (l ψ₁) (l ∘ y₁) = algebraMap w687479 Ω c • v489398 w687479 (l ψ₂) (l ∘ y₂) := by
  rw [w096168 hM l h, map_mul, AlgHom.commutes, w097526]

theorem w736280 (l : Φ →ₐ[w687479] Ω) (a b : F →ₐ[w687479] Φ) (φ : F) (x : Fin g → F) :
    w950081 (l.comp a) (l.comp b) φ x = v489398 w687479 (l (a φ * b φ)) (l ∘ Fin.append (a ∘ x) (b ∘ x)) := by
  have e : l ∘ Fin.append (a ∘ x) (b ∘ x) = Fin.append ((l.comp a) ∘ x) ((l.comp b) ∘ x) := by
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n
    · simp only [Function.comp_apply, Fin.append_left]; rfl
    · simp only [Function.comp_apply, Fin.append_right]; rfl
  rw [e, map_mul]
  rfl

def v798633 (g : ℕ) : Fin (g + g) ≃ Bool × Fin g :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm

theorem w154923 (a b : F →ₐ[w687479] Φ) (u v : Fin g → F) :
    (fun n => (cond (v798633 g n).1 b a) (cond (v798633 g n).1 v u (v798633 g n).2)) =
      Fin.append (a ∘ u) (b ∘ v) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [v798633, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [v798633, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem w167630 (a b : F →ₐ[w687479] Φ) (x : Fin g → F) :
    (fun n => (cond (v798633 g n).1 b a) (x (v798633 g n).2)) = Fin.append (a ∘ x) (b ∘ x) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [v798633, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [v798633, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem w334878 {a : F →ₐ[w687479] Φ} {b : F →ₐ[w687479] Φ} (ι : F →ₐ[w687479] F) (h : v873174 a b) :
    v873174 (a.comp ι) b := fun n y hy =>
  h n (ι ∘ y) (hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))

theorem w023193 {a b : F →ₐ[w687479] Φ} (h : v873174 a b) {n : ℕ} {y : Fin n → F}
    (hy : LinearIndependent w687479 y) :
    LinearIndependent (IntermediateField.adjoin w687479 (Set.range b)) (a ∘ y) := by
  letI := (b : F →+* Φ).toAlgebra
  have h' := h n y hy
  rw [Fintype.linearIndependent_iff] at h' ⊢
  intro c hc i
  have hle : IntermediateField.adjoin w687479 (Set.range b) ≤ b.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  choose f hf using fun j => AlgHom.mem_fieldRange.1 (hle (c j).2)
  have w029106 := h' f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf] using hc)
  have hi := congrArg b (w029106 i)
  rw [map_zero, hf i] at hi
  exact Subtype.ext hi

theorem v457027 (hPL : w594725) {a b : F →ₐ[w687479] Φ} (h : w919700 a b) :
    v754733 (E := fun _ : Bool => F) fun j => cond j b a := by
  have hd : v873174 a b := (((hPL F F).2 Φ a b).2.1.1 h).1
  have hd' : v873174 b a := ((hPL F F).2 Φ a b).1 hd
  intro j n y hy
  dsimp only
  cases j
  · have e : (⋃ (j' : Bool) (_ : j' ≠ false), Set.range ⇑(cond j' b a)) = Set.range b := by ext; simp
    rw [e]
    exact w023193 hd hy
  · have e : (⋃ (j' : Bool) (_ : j' ≠ true), Set.range ⇑(cond j' b a)) = Set.range a := by ext; simp
    rw [e]
    exact w023193 hd' hy

theorem w477668 (hPL : w594725) {a b : F →ₐ[w687479] Φ} (h : w919700 a b) :
    IntermediateField.adjoin w687479 (⋃ j : Bool, Set.range ⇑(cond j b a)) = ⊤ := by
  have e : (⋃ j : Bool, Set.range ⇑(cond j b a)) = Set.range a ∪ Set.range b := by
    ext; simp [Bool.exists_bool]
  rw [e]
  exact (((hPL F F).2 Φ a b).2.1.1 h).2

theorem w364170 (hb : w939704) (ha : w287580) (hPL : w594725) {a b : F →ₐ[w687479] Φ}
    (h : w919700 a b) {φ : F} {x : Fin g → F} (hr : v024771 φ x) :
    v024771 (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x)) := by
  obtain ⟨hx, hφ, hσ⟩ := hr
  have hB : v359387 w687479 (fun n => (cond (v798633 g n).1 b a) (x (v798633 g n).2)) :=
    hb Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (v798633 g) (fun _ => φ) (fun _ => x)
      (v457027 hPL h) (w477668 hPL h) (fun _ => hx) (fun _ => hφ)
  have hA : ∀ σ : w687479 →+* ℂ, (∀ _ : Bool, w144350 σ φ x < ⊤) →
      w144350 σ (∏ j : Bool, (cond j b a) φ) (fun n => (cond (v798633 g n).1 b a) (x (v798633 g n).2)) =
        ∏ _j : Bool, w144350 σ φ x :=
    ha Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (v798633 g) (fun _ => φ) (fun _ => x)
      (v457027 hPL h) (w477668 hPL h) (fun _ => hx) (fun _ => hφ)
  rw [w167630] at hB hA
  have e : a φ * b φ = ∏ j : Bool, (cond j b a) φ := by simp [Fintype.prod_bool, mul_comm]
  refine ⟨hB, mul_ne_zero ((map_ne_zero a).2 hφ) ((map_ne_zero b).2 hφ), fun σ => ?_⟩
  rw [e, hA σ fun _ => (hσ σ).2, Fintype.prod_bool]
  exact ⟨ENNReal.mul_pos (hσ σ).1.ne' (hσ σ).1.ne', ENNReal.mul_lt_top (hσ σ).2 (hσ σ).2⟩

theorem w892260 (w190408 : w016076) {φ : F} {x : Fin g → F} (hx : v359387 w687479 x) (hφ : φ ≠ 0)
    {ι : F →ₐ[w687479] F} {k : F} (hk : v489398 w687479 (ι φ) (ι ∘ x) = v489398 w687479 k x) (α β : F →ₐ[w687479] Φ) :
    w950081 α (β.comp ι) φ x = β (k / φ) • w950081 α β φ x := by
  have hP : v489398 w687479 (∏ j : Bool, (cond j β α) (cond j k φ))
      (fun n => (cond (v798633 g n).1 β α) (x (v798633 g n).2)) =
      v489398 w687479 (∏ j : Bool, (cond j β α) (cond j (ι φ) φ))
        (fun n => (cond (v798633 g n).1 β α) (cond (v798633 g n).1 (ι ∘ x) x (v798633 g n).2)) :=
    w190408 Bool (fun _ => F) Φ (fun j => cond j β α) g (g + g) (v798633 g) (fun j => cond j k φ)
      (fun j => cond j (ι φ) φ) (fun _ => x) (fun j => cond j (ι ∘ x) x) (fun _ => hx)
      (fun j => by cases j; exacts [rfl, hk.symm])
  rw [w167630, w154923] at hP
  simp only [Fintype.prod_bool, cond_true, cond_false] at hP
  have hβ : β k = β (k / φ) * β φ := by rw [← map_mul, div_mul_cancel₀ k hφ]
  change v489398 w687479 (α φ * β (ι φ)) (Fin.append (α ∘ x) (β ∘ (ι ∘ x))) = _
  rw [mul_comm, ← hP, hβ, w950081, ← w097526]
  congr 1
  ring

end v922250

open v922250 in
public theorem w522810 : w415990 := by
  intro hF hPL hT F _ _ G s g φ x Φ _ _ i₁ i₂ φ' x' hr w728137 hS
  have hx : v359387 w687479 x := hr.1
  have hφ : φ ≠ 0 := hr.2.1
  have hB := hF.w625828
  have hM := hF.w188922
  obtain ⟨τ, -, hμ, w883237⟩ := hT F G s g x F Φ i₁ i₂ (AlgHom.id w687479 F) hx w728137
  rw [AlgHom.comp_id] at w883237
  generalize (τ : Φ →ₐ[w687479] Φ).comp i₁ = μ at hμ w883237
  have R₁ := w364170 hF.w120625 hF.w380919 hPL w728137 hr
  have R₂ := w364170 hF.w120625 hF.w380919 hPL hμ hr
  obtain ⟨c₁, hc₁⟩ := (hS.2.2 _ _).1 R₁
  obtain ⟨c₂, hc₂⟩ := (hS.2.2 _ _).1 R₂
  have P₁ : v489398 w687479 (i₁ φ * i₂ φ) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) ≠ 0 := w152410 hB R₁.1.1 R₁.2.1
  have w323533 : c₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, ← zero_mul (0 : Φ), w097526 (0 : Φ), zero_smul] at hc₁
    exact P₁ hc₁
  have w518293 : v489398 w687479 (μ φ * i₂ φ) (Fin.append (μ ∘ x) (i₂ ∘ x)) =
      v489398 w687479 (algebraMap w687479 Φ (c₂ / c₁) * (i₁ φ * i₂ φ)) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) := by
    rw [hc₂, w097526 (algebraMap w687479 Φ c₂), w097526 (algebraMap w687479 Φ (c₂ / c₁)), hc₁,
      w097526 (algebraMap w687479 Φ c₁), smul_smul, ← map_mul, div_mul_cancel₀ c₂ w323533]
  have carry : ∀ {Ω : Type} [Field Ω] [Algebra w687479 Ω] (a b c : F →ₐ[w687479] Ω), v873174 a b →
      G.pt c = G.pt a + G.pt b → w950081 c b φ x = algebraMap w687479 Ω (c₂ / c₁) • w950081 a b φ x := by
    intro Ω _ _ a b c hd hc
    obtain ⟨l, rfl, rfl⟩ := ((hPL F F).2 Ω a b).2.2 Φ i₁ i₂ w728137 hd
    have w005232 : c = l.comp μ := G.injective _ _ (by
      rw [hc, ← G.map_pt l i₁, ← G.map_pt l i₂, ← G.map_pt l μ, w883237, map_add])
    subst w005232
    rw [w736280 l μ i₂ φ x, w736280 l i₁ i₂ φ x]
    exact w732128 hM l _ w518293
  obtain ⟨ι, hι⟩ := G.neg
  obtain ⟨k, hk, -⟩ := ((hB w687479 F g x).2.2 hx).1 (v489398 w687479 (ι φ) (ι ∘ x))
  have w532320 : k ≠ 0 := by
    rintro rfl
    rw [← zero_mul (0 : F), w097526 (0 : F), zero_smul] at hk
    exact w152410 hB (hx.1.map' (ι : F →+* F).injective) ((map_ne_zero ι).2 hφ) hk
  have w021016 : v873174 μ i₂ := (((hPL F F).2 Φ μ i₂).2.1.1 hμ).1
  have hd' : v873174 μ (i₂.comp ι) :=
    ((hPL F F).2 Φ (i₂.comp ι) μ).1 (w334878 ι (((hPL F F).2 Φ μ i₂).1 w021016))
  have w575759 : G.pt i₁ = G.pt μ + G.pt (i₂.comp ι) := by
    rw [w883237, ← G.map_pt i₂ ι, hι, map_neg, G.map_pt i₂ (AlgHom.id w687479 F), AlgHom.comp_id, add_neg_cancel_right]
  have K := carry μ (i₂.comp ι) i₁ hd' w575759
  rw [w892260 hF.w918977 hx hφ hk i₁ i₂, w892260 hF.w918977 hx hφ hk μ i₂]
    at K
  have key₁ : w950081 μ i₂ φ x = algebraMap w687479 Φ (c₂ / c₁) • w950081 i₁ i₂ φ x :=
    w518293.trans (w097526 _ _ _)
  rw [key₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at K
  have hu : i₂ (k / φ) ≠ 0 := (map_ne_zero i₂).2 (div_ne_zero w532320 hφ)
  have hε : c₂ / c₁ * (c₂ / c₁) = 1 := by
    have h0 := (smul_eq_zero.1 K).resolve_right P₁
    have h1 : i₂ (k / φ) * (1 - algebraMap w687479 Φ (c₂ / c₁ * (c₂ / c₁))) = 0 := by
      rw [map_mul, ← h0]; ring
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    exact (algebraMap w687479 Φ).injective (by rw [← h2, map_one])
  refine ⟨hx, hφ, ?_⟩
  intro Ω _ _ a b c hab hc
  show w950081 c b φ x = w950081 a b φ x ∨ w950081 c b φ x = -w950081 a b φ x
  rw [carry a b c (((hPL F F).2 Ω a b).2.1.1 hab).1 hc]
  rcases mul_self_eq_one_iff.1 hε with h | h
  · left; rw [h, map_one, one_smul]
  · right; rw [h, map_neg, map_one, neg_one_smul]

end w439130.w611278.w561494
