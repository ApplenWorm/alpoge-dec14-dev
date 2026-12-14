module

public import P.M04396
public import P.M08298
public import P.M67785
public import P.M18884
public import P.M63919
public import P.M62115
public import P.M39468
public import P.M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w450190

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w648824 w920300.w949905

variable {w : w883580.w178017}

open Classical in
private theorem w246806 {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {f : Γ → Θ} (hf : v527728 f)
    (P : Θ → Prop) :
    (Finset.univ.filter fun x => P (f x)).card * Fintype.card Θ =
      (Finset.univ.filter P).card * Fintype.card Γ := by
  have h1 : (Finset.univ.filter fun x => P (f x)).card =
      ∑ c ∈ Finset.univ.filter P, (Finset.univ.filter fun x => f x = c).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)]
    · refine Finset.sum_congr rfl fun c hc => ?_
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ hc, h⟩
    · intro x hx
      simpa using hx
  have h2 : ∀ c, (Finset.univ.filter fun x => f x = c).card * Fintype.card Θ = Fintype.card Γ := by
    intro c
    have := hf c
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  rw [h1, Finset.sum_mul, Finset.sum_congr rfl fun c _ => h2 c, Finset.sum_const, smul_eq_mul]

private theorem w813157 {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {f : Γ → Δ} {g : Δ → Θ}
    (hf : v527728 f) (hg : v527728 g) : v527728 (g ∘ f) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have a1 := w246806 hf (fun d => g d = c)
  have a2 := hg c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at a2
  rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | hpos
  · have : IsEmpty Δ := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty Γ := ⟨fun x => isEmptyElim (f x)⟩
    simp [Fintype.card_eq_zero]
  · apply Nat.eq_of_mul_eq_mul_right hpos
    calc (Finset.univ.filter fun x => (g ∘ f) x = c).card * Fintype.card Θ * Fintype.card Δ
        = (Finset.univ.filter fun x => g (f x) = c).card * Fintype.card Δ * Fintype.card Θ := by
          simp only [Function.comp]; ring
      _ = (Finset.univ.filter fun d => g d = c).card * Fintype.card Θ * Fintype.card Γ := by
          rw [a1]; ring
      _ = Fintype.card Γ * Fintype.card Δ := by rw [a2]; ring

private theorem w379981 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    {ξ w005195 : w889322 w Γ} {y y' : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hξ : ∀ A, ξ.Y A = w005195.Y A) (hy : ∀ X, y.Y X = y'.Y X) : Le act w005195 y' δ := by
  refine ⟨h.1, fun A X w611673 => ?_⟩
  rw [← hξ, ← hξ, ← hy]
  exact h.2 A X w611673

private theorem w226426 {Γ Δ Θ w223361 : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype w223361]
    {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ)
    (ψ : Δ → w223361) (b : w223361 → Θ → Θ) (hb : ∀ e, Function.Injective (b e))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) : Le act (w062687 ρ φ ξ) (w062687 ρ ψ y) δ := by
  have h' := v637389 h (w461069 h.1 ρ φ ψ b hb hφ)
  rw [add_zero] at h'
  refine w379981 h' (fun A => ?_) (fun X => ?_)
  · show ξ.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [w305512]
    rfl
  · show y.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ _) = _
    rw [w305512]
    rfl

private theorem w644656 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Injective fun a : ∀ α, ZMod (Q α) => w961946 a d := by
  intro a a' h
  funext α
  have h' := congrFun h α
  simp only [w961946] at h'
  exact add_right_cancel h'

private theorem w495977 {σ : Type} [Fintype σ] {Q₀ Q q q' : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) :
    Function.Bijective fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) =>
      (w961946 p.1 d.1, w961946 p.2 d.2) := by
  rw [← Finite.injective_iff_bijective]
  intro p p' h
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (w644656 d.1 h.1) (w644656 d.2 h.2)

theorem w871883 {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] (hT : w841544 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {q q' Q₀ Q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q' α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (w002768 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ' : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q' α)
    (θ : ℝ≥0) (J₀ : ∀ α, w.w514595 sc (Q₀ α) (a α)) (y : w889322 w (∀ α, ZMod (q α))) {δ₁ : ℝ}
    (h : Le w961946 (w889322.v361912 fun α => (J₀ α).tow223076.tow889322) y δ₁) :
    Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (w961946 b.1 d.1, w961946 b.2 d.2))
      (w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ Q' (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)))))
      (w145985 θ (w062687 θ Prod.fst (v815277 2 Prod.fst Prod.snd (w607383 θ q' y))))
      (δ₁ + v670591 sc 1 * √(Fintype.card σ)) := by
  classical
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w910656 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w646646 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have w551961 : (0 : ℝ) ≤ 2 * Fintype.card σ * (sc.T ^ 4)⁻¹ := by positivity
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have h2 : (2 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 5000))) hT.1
    have h3 : (2 : ℝ) ≤ sc.T ^ 3 := le_trans h2 (le_self_pow₀ w857782 (by norm_num))
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      calc 2 * sc.T ≤ sc.T ^ 3 * sc.T := mul_le_mul_of_nonneg_right h3 w404670.le
        _ = sc.T ^ 4 := by ring
    have w463283 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans hσ w910656
    rw [mul_inv_le_iff₀ (by positivity), one_mul]
    linarith
  have hS0 : 0 ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => w002768 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_right hσ (by positivity)
      _ = sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) := (Real.rpow_add w404670 _ _).symm
      _ ≤ sc.T := by
        calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
          _ = sc.T := Real.rpow_one _
  have h1 := w854150 h (w729184 (Q₀ := q) (Q := q'))
  have hj : v527728 (fun p : Unit × ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) => w961946 p.2.1 p.2.2) :=
    w813157 (w650351 (Φ := Unit)) (w729184 (Q₀ := Q₀) (Q := Q'))
  have hn : w623087 (w062687 1 Prod.fst (v663963 _ hj (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)))
      (w062687 1 Prod.fst (v663963 Prod.snd w650351
        (v663963 _ (w729184 (Q₀ := Q₀) (Q := Q')) (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)))) 0 :=
    fun X _ => (dist_self _).le
  have hc := w065464.w551930 (Q₀ := Q₀) (Q := Q') (q := q) (q' := q') w857782 hq hQ'
  have h2 := v477383.w975252 (act' := fun (p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α)))
      (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) => (w961946 p.1 d.1, w961946 p.2 d.2))
    w495977 hj 1 hn (w947750 hT hσ w002768 J₀ (S := ∑ α, Real.log (Q₀ α)) le_rfl) w551961 hτ1
    (by convert hc using 4) h1
  have h3 := w226426 h2 θ Prod.snd Prod.snd (fun e x => w961946 x e) (fun e => w644656 e)
    (fun _ _ => rfl)
  have w977972 : Le (fun (b : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q' α))) (d : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) =>
        (w961946 b.1 d.1, w961946 b.2 d.2))
      (w607383 θ Q' (w889322.v361912 fun α => (J₀ α).tow223076.tow889322)) (w607383 θ q' y) _ :=
    w379981 h3 (fun A => rfl) (fun X => rfl)
  have h4 := w226426 w977972 2 Prod.fst Prod.fst (fun e x => w961946 x e) (fun e => w644656 e)
    (fun _ _ => rfl)
  have h5 := w226426 h4 2 Prod.snd Prod.snd (fun e x => w961946 x e) (fun e => w644656 e)
    (fun _ _ => rfl)
  have w911673 := w920738 h5 2
  have h7 := w226426 w911673 θ Prod.fst Prod.fst (fun e x => w961946 x e) (fun e => w644656 e)
    (fun _ _ => rfl)
  have w376869 := w920738 h7 θ
  refine w879698 w376869 ?_
  have hb := w319290 hT w646646 hσ w551961 le_rfl hS0 hS
  have he0 : 0 < sc.e := sc.w126749
  have hf1 : 0 ≤ w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
  have hf2 : 0 ≤ w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := Real.sqrt_nonneg _
  have hx1 : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * w176568 (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) := by
    positivity
  have hx2 : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * w176568 (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) := by
    positivity
  linarith

end w920300.w450190
