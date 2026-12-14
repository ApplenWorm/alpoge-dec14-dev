module

public import P.M36193
public import P.M11194

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w699014
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} (B : w882689 X)

def w363837 : Set (M.F × M.F) :=
  {g | ∃ δ : w354910 (p := p), (∃ s t, s ≠ t ∧ g = ((B.w740982 δ).w803705 s, (B.w740982 δ).w803705 t)) ∨
    (∃ s, g = ((B.w740982 δ).F (w613539 s), (B.w740982 δ).H (w953457 s))) ∨ g = ((B.w740982 δ).V, (B.w740982 δ).V')}
theorem w130504 (δ) {s t} (h : s ≠ t) : ((B.w740982 δ).w803705 s, (B.w740982 δ).w803705 t) ∈ w363837 B := ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem w926906 (δ s) : ((B.w740982 δ).F (w613539 s), (B.w740982 δ).H (w953457 s)) ∈ w363837 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem w507225 (δ) : ((B.w740982 δ).V, (B.w740982 δ).V') ∈ w363837 B := ⟨δ, .inr (.inr rfl)⟩
theorem w627566 : ∀ g ∈ w363837 B, w560912.w880964 g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  exacts [w447189 _ h, w066619 _ (w155416 s) (w118373 s), w816516 _]
theorem w698657 (δ ψ s) :
    w560912.w746031 ((B.w740982 δ).F (w613539 s)) ((B.w740982 δ).H (w953457 s)) ((B.w740982 ψ).F (w924615 s)) :=
  (B.v670676 ψ δ).w381038 (w155416 s) (w118373 s) (w888454 s) (.inl (w281005 s))
theorem w013902 (ψ) : ∀ g ∈ w363837 B, w560912.w746031 g.1 g.2 (B.w740982 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (w353390 (w447189 _ h) (w816516 _) ((B.v670676 δ ψ).w341521 s).1 ((B.v670676 δ ψ).w341521 t).1).1
  · rw [w475575 _ s]
    exact w867545 (w066619 _ (w155416 s) (w118373 s)) (w698657 B δ ψ s)
      ((B.v670676 ψ δ).w381038 (w155416 s) (w118373 s) (w507759 s) (.inr ⟨1, by simp⟩))
  · have h₀ := ((B.v670676 ψ δ).w341521 ((0 : ZMod p) : OnePoint (ZMod p))).2.1
    rw [w066559] at h₀
    exact w867545 (w816516 _) h₀ ((B.v670676 ψ δ).w341521 OnePoint.infty).2.1

def w199009 (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, w530770 (z s) ((B.w740982 δ).F (w613539 s)) = 0 ∧ w530770 (z s) ((B.w740982 δ).H (w953457 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem w199009.w990904 (hz : w199009 B z) (δ s) :
    w560912.w746031 ((B.w740982 δ).F (w613539 s)) ((B.w740982 δ).H (w953457 s)) (z s) :=
  ((w627566 B _ (w926906 B δ s)).w584887 _).2 (by rw [(hz δ s).1, (hz δ s).2, add_zero])
theorem w199009.w554839 (hz : w199009 B z) (σ : v750023 (w363837 B)) (ψ s) :
    w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V) = w530770 (σ.d.w392085 (z s)) (σ.d.w392085 ((B.w740982 ψ).F (w924615 s))) := by
  have w224517 := σ.w224517 _ (w926906 B ψ s)
  have h₁ := w033369 σ.d w224517 (hz.w990904 ψ s)
  have h₂ := w033369 σ.d w224517 (w698657 B ψ ψ s)
  rw [w475575 _ s, (σ.w939713 (w926906 B ψ s) (w698657 B ψ ψ s)).1,
    w478944.w828581 w224517 ((w224517.w584887 _).1 h₂.1) ((w224517.w584887 _).1 h₁.1), h₁.2.1, (hz ψ s).1, add_zero]
theorem w199009.w875756 (hz : w199009 B z) (σ : v750023 (w363837 B)) (ψ s) :
    w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V) / 2 ≤ w530770 (σ.d.w392085 (z s)) (σ.d.w392085 ((B.w740982 ψ).w803705 s)) := by
  have h₁ := w828581 (σ.d.w392085 (z s)) (σ.d.w392085 ((B.w740982 ψ).F (w924615 s))) (σ.d.w392085 ((B.w740982 ψ).H (w953457 s)))
  have h₂ := w501434 σ.d (z s) ((B.w740982 ψ).H (w953457 s))
  rw [hz.w554839, w803705, w823820, (σ.w939713 (w926906 B ψ s) (w698657 B ψ ψ s)).2, w659468]
  rw [(hz ψ s).2] at h₂
  push_cast
  linarith

def w211167 (z : OnePoint (ZMod p) → M.F) (σ : v750023 (w363837 B)) (ψ : w354910 (p := p)) : ℝ :=
  ∑ s, w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V)
theorem w612760 : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  have h : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
  rw [h, Fintype.card_option, ZMod.card, Nat.cast_succ]

theorem w136143 [IsAlgClosed K] (hM : M.v296260 = 1) (σ : v750023 (w363837 B)) {u} (hu : (B.w740982 u).w775541) :
    w980156 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.w392085 ((B.w740982 u).w803705 s)) = 0 := by
  have hn : ∀ s, w225675 ((B.w740982 u).w803705 s) = w225675 ((B.w740982 u).w803705 OnePoint.infty) := fun s => by
    rw [← sq_eq_sq₀ (w603083 _) (w603083 _), w220196, w220196]
  have h₁ : (p - 1) * w225675 ((B.w740982 u).w803705 OnePoint.infty) = w980156 (B.w740982 u).w803705 := by
    rw [← show w225675 _ = _ from hu, v287062.star, w980156]
    simp only [_root_.one_smul]
  exact w930638 ((w794493 σ.d).trans hM) (fun s => σ.d.w392085 ((B.w740982 u).w803705 s))
    (fun s t h => σ.w224517 ((B.w740982 u).w803705 s, (B.w740982 u).w803705 t) (w130504 B u h))
    (fun s => (w305770 σ.d _).trans (hn s)) (h₁.trans_le (w841785 hM σ.d (B.w740982 u).w803705))

theorem w199009.w370156 [IsAlgClosed K] (hM : M.v296260 = 1) (hz : w199009 B z) (σ : v750023 (w363837 B)) {u}
    (hu : (B.w740982 u).w775541) :
    w980156 z ^ 2 ≤ (p + 1) * ∑ s, w225675 (z s) ^ 2 - 2 * w211167 z σ u + 2 * w225675 ((B.w740982 u).f 0) ^ 2 := by
  have hk : (0 : ℝ) < p + 1 := by positivity
  set L : OnePoint (ZMod p) → σ.N.F := fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.w392085 ((B.w740982 u).w803705 s) with hL
  have h₁ : w980156 z ≤ ∑ s, dist (σ.d.w392085 (z s)) (L s) := by
    have h := w620413 ((w794493 σ.d).trans hM) (fun s => σ.d.w392085 (z s)) L
    rw [hL, w136143 hM σ hu, zero_add] at h
    exact (w841785 hM σ.d z).trans h
  have h₂ : ∀ s, (p + 1) * dist (σ.d.w392085 (z s)) (L s) ^ 2 ≤ (p + 1) * w225675 (z s) ^ 2 -
      2 * w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 u).V) + 2 * w225675 ((B.w740982 u).f 0) ^ 2 / (p + 1) := fun s => by
    have h := hz.w875756 σ u s
    rw [v758105, hL, w889675, w659468, w305770, w305770, mul_pow, w220196]
    push_cast
    have e : ∀ n f i : ℝ, (p + 1 : ℝ) * (n + (2 / (p + 1)) ^ 2 * (f / 2) - 2 * (2 / (p + 1) * i)) =
        (p + 1) * n - 4 * i + 2 * f / (p + 1) := fun n f i => by field_simp; ring
    rw [e]
    linarith
  have h₃ := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun s => dist (σ.d.w392085 (z s)) (L s))
  rw [Finset.card_univ, w612760, Finset.mul_sum] at h₃
  have h₄ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₂ s
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum _ _ (2 : ℝ), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, w612760, mul_div_cancel₀ _ hk.ne', ← Finset.mul_sum _ (fun s => w225675 (z s) ^ 2)] at h₄
  exact ((pow_le_pow_left₀ (w603083 _) h₁ 2).trans h₃).trans h₄

def w119097 (z : OnePoint (ZMod p) → M.F) (c : w354910 (p := p)) (σ : v750023 (w363837 B)) (ψ : w354910 (p := p)) : ℝ :=
  w211167 z σ ψ - (p + 1) * w087324 (B.w740982 ψ) (B.w740982 c)
variable {c : w354910 (p := p)}
theorem w872124 (σ : v750023 (w363837 B)) (t : ℝ≥0) (ψ) : w119097 z c σ (ψ.smul t) = t * w119097 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  simp only [w119097, w211167, w087324, w736312 h, w849428, w823820, w659468, h.1]
  rw [← Finset.mul_sum, f, w532822, w126598]
  ring
def w994276 (B : w882689 X) (z : OnePoint (ZMod p) → M.F) (c : w354910 (p := p)) : ℝ :=
  2 * ∑ s, w225675 (z s) + (p + 1) * w225675 ((B.w740982 c).f 0)
theorem w072155 : 0 ≤ w994276 B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => w603083 _))
    (mul_nonneg (by positivity) (w603083 _))
theorem w420414 (σ : v750023 (w363837 B)) (ψ ψ') :
    w119097 z c σ ψ ≤ w119097 z c σ ψ' + w994276 B z c * dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) := by
  set ρ := dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) with hρ
  have h₁ : ∀ s, w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V) ≤
      w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ').V) + w225675 (z s) * (2 * ρ) := fun s => by
    have h := w000746 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V) (σ.d.w392085 (B.w740982 ψ').V)
    have h' := (w704508 σ.d).dist_le_mul (B.w740982 ψ).V (B.w740982 ψ').V
    rw [NNReal.coe_one, one_mul] at h'
    rw [w305770] at h
    linarith [mul_le_mul_of_nonneg_left (h'.trans (w220261 (B.v670676 ψ ψ'))) (w603083 (z s))]
  have h₂ := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => h₁ s
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h₂
  have h₃ := w000746 ((B.w740982 c).f 0) ((B.w740982 ψ').f 0) ((B.w740982 ψ).f 0)
  rw [dist_comm, ← hρ, w044525, w044525 ((B.w740982 c).f 0)] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show (0 : ℝ) ≤ p + 1 by positivity)
  simp only [w119097, w211167, w994276, w087324]
  linarith

def v475981 (B : w882689 X) (z : OnePoint (ZMod p) → M.F) (c ψ : w354910 (p := p)) (C : ℝ) : Prop :=
  ∀ σ : v750023 (w363837 B), w119097 z c σ ψ ≤ C
theorem v475981.v637389 {w652736 ψ₁ ψ C} (h : v475981 B z c w652736 C) (hs : w499469 (B.w740982 w652736) (B.w740982 ψ₁) (B.w740982 ψ))
    (σ : v750023 (w363837 B)) : w119097 z c σ ψ ≤ C + w119097 z c σ ψ₁ := by
  obtain ⟨τ, hle, heq, w081924⟩ := σ.w358266 (w013902 B ψ₁)
  have h₁ : w211167 z σ ψ ≤ w211167 z τ ψ := Finset.sum_le_sum fun s _ => hle (z s) (B.w740982 ψ).V
  have h₂ : w211167 z τ ψ₁ = w211167 z σ ψ₁ := Finset.sum_congr rfl fun s _ => heq (z s)
  have h₃ : w211167 z τ ψ = w211167 z τ w652736 + w211167 z τ ψ₁ := by
    have hk := w013902 B w652736 _ (w507225 B ψ₁)
    dsimp only at hk
    rw [w211167, w211167, w211167, ← Finset.sum_add_distrib, w626925 hs, (τ.w939713 (w507225 B ψ₁) hk).1]
    exact Finset.sum_congr rfl fun s _ => w081924 (z s) (B.w740982 w652736).V
  have h₄ := h τ
  rw [w119097] at h₄
  rw [w119097, w119097, hs.w087324 (B.v670676 w652736 c) (B.v670676 ψ₁ c)]
  linarith
theorem v475981.add {w652736 ψ₁ ψ C₀ C₁} (h₀ : v475981 B z c w652736 C₀) (h₁ : v475981 B z c ψ₁ C₁)
    (hs : w499469 (B.w740982 w652736) (B.w740982 ψ₁) (B.w740982 ψ)) : v475981 B z c ψ (C₀ + C₁) :=
  fun σ => (h₀.v637389 hs σ).trans (by linarith [h₁ σ])
theorem v475981.w586441 {ψ ψ' C ρ} (h : v475981 B z c ψ' C) (hρ : dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) ≤ ρ) :
    v475981 B z c ψ (C + w994276 B z c * ρ) :=
  fun σ => (w420414 σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ w072155))

end w357961.w080701.w699014
