module

public import P.M36193
public import P.M11194

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w699014
open w903466 v767560 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : w322504.{0} K} {a : w696799 (w921064 p) M} {X : v287062 a} (B : w882689 X)
def w363837 : Set (M.F × M.F) :=
  {g | ∃ δ : w354910 (p := p), (∃ s t, s ≠ t ∧ g = ((B.w740982 δ).w803705 s, (B.w740982 δ).w803705 t)) ∨
    (∃ s, g = ((B.w740982 δ).F (w613539 s), (B.w740982 δ).H (w953457 s))) ∨
      g = ((B.w740982 δ).V, (B.w740982 δ).V')}
theorem w130504 (δ) {s t} (h : s ≠ t) : ((B.w740982 δ).w803705 s, (B.w740982 δ).w803705 t) ∈ w363837 B :=
  ⟨δ, .inl ⟨s, t, h, rfl⟩⟩
theorem w926906 (δ s) : ((B.w740982 δ).F (w613539 s), (B.w740982 δ).H (w953457 s)) ∈ w363837 B :=
  ⟨δ, .inr (.inl ⟨s, rfl⟩)⟩
theorem w507225 (δ) : ((B.w740982 δ).V, (B.w740982 δ).V') ∈ w363837 B := ⟨δ, .inr (.inr rfl)⟩
theorem w627566 : ∀ g ∈ w363837 B, w560912.w880964 g.1 g.2 := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · exact (B.w740982 δ).w447189 h
  · exact (B.w740982 δ).w066619 (w155416 s) (w118373 s)
  · exact (B.w740982 δ).w816516
theorem w698657 (δ ψ s) :
    w560912.w746031 ((B.w740982 δ).F (w613539 s)) ((B.w740982 δ).H (w953457 s)) ((B.w740982 ψ).F (w924615 s)) :=
  (B.v670676 ψ δ).w381038 (w155416 s) (w118373 s) (w888454 s)
    (.inl (w281005 s))
theorem w013902 (ψ) : ∀ g ∈ w363837 B, w560912.w746031 g.1 g.2 (B.w740982 ψ).V := by
  rintro _ ⟨δ, ⟨s, t, h, rfl⟩ | ⟨s, rfl⟩ | rfl⟩
  · have k := (B.v670676 δ ψ).w341521
    have o : w560912.w880964 ((B.w740982 δ).w803705 s) ((B.w740982 δ).w803705 t) := (B.w740982 δ).w447189 h
    refine (o.w584887 _).2 (le_antisymm (o.w572674 _) ?_)
    linarith [o.w572674 (B.w740982 ψ).V', ((B.w740982 ψ).w816516.w584887 _).1 (k s).1,
      ((B.w740982 ψ).w816516.w584887 _).1 (k t).1, w044525 ((B.w740982 δ).w803705 s) (B.w740982 ψ).V,
      w044525 ((B.w740982 δ).w803705 s) (B.w740982 ψ).V', w044525 ((B.w740982 δ).w803705 t) (B.w740982 ψ).V,
      w044525 ((B.w740982 δ).w803705 t) (B.w740982 ψ).V']
  · rw [w699014.w475575 _ s]
    exact ((B.w740982 δ).w066619 (w155416 s) (w118373 s)).w867545
      (w698657 B δ ψ s)
      ((B.v670676 ψ δ).w381038 (w155416 s) (w118373 s) (w507759 s)
        (.inr ⟨1, (one_smul _ _).symm⟩))
  · have k := (B.v670676 ψ δ).w341521
    exact (B.w740982 δ).w816516.w867545 (by simpa only [w066559] using (k (0 : ZMod p)).2.1)
      (k OnePoint.infty).2.1
def w199009 (z : OnePoint (ZMod p) → M.F) : Prop :=
  ∀ δ s, w530770 (z s) ((B.w740982 δ).F (w613539 s)) = 0 ∧ w530770 (z s) ((B.w740982 δ).H (w953457 s)) = 0
variable {B} {z : OnePoint (ZMod p) → M.F}
theorem w199009.w990904 (hz : w199009 B z) (δ s) :
    w560912.w746031 ((B.w740982 δ).F (w613539 s)) ((B.w740982 δ).H (w953457 s)) (z s) :=
  (((B.w740982 δ).w066619 (w155416 s) (w118373 s)).w584887 _).2
    (by rw [(hz δ s).1, (hz δ s).2, add_zero])
private theorem w199009.w916144 (hz : w199009 B z) (σ : v750023 (w363837 B)) (δ s) :
    w530770 (σ.d.w392085 (z s)) (σ.d.w392085 ((B.w740982 δ).F (w613539 s))) = 0 ∧
      w530770 (σ.d.w392085 (z s)) (σ.d.w392085 ((B.w740982 δ).H (w953457 s))) = 0 := by
  obtain ⟨-, h₁, h₂⟩ := w033369 σ.d (σ.w224517 (_, _) (w926906 B δ s)) (hz.w990904 δ s)
  exact ⟨h₁.trans (hz δ s).1, h₂.trans (hz δ s).2⟩
theorem w199009.w554839 (hz : w199009 B z) (σ : v750023 (w363837 B)) (ψ s) :
    w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V) =
      w530770 (σ.d.w392085 (z s)) (σ.d.w392085 ((B.w740982 ψ).F (w924615 s))) := by
  have hg := w926906 B ψ s
  have o : w560912.w880964 (σ.d.w392085 ((B.w740982 ψ).F (w613539 s))) (σ.d.w392085 ((B.w740982 ψ).H (w953457 s))) :=
    σ.w224517 (_, _) hg
  rw [w699014.w475575 _ s, (σ.w939713 hg (w698657 B ψ ψ s)).1,
    w478944.w828581 o ((o.w584887 _).1 (w033369 σ.d o (w698657 B ψ ψ s)).1)
      ((o.w584887 _).1 (w033369 σ.d o (hz.w990904 ψ s)).1), (hz.w916144 σ ψ s).1, add_zero]
theorem w199009.w875756 (hz : w199009 B z) (σ : v750023 (w363837 B)) (ψ s) :
    w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V) / 2 ≤
      w530770 (σ.d.w392085 (z s)) (σ.d.w392085 ((B.w740982 ψ).w803705 s)) := by
  have hg := w926906 B ψ s
  have o : w560912.w880964 (σ.d.w392085 ((B.w740982 ψ).F (w613539 s))) (σ.d.w392085 ((B.w740982 ψ).H (w953457 s))) :=
    σ.w224517 (_, _) hg
  have w349351 := (o.w584887 _).1 (w033369 σ.d o (w698657 B ψ ψ s)).1
  have w776711 := (o.w584887 _).1 (w033369 σ.d o (hz.w990904 ψ s)).1
  have e := w478944.w828581 (x := σ.d.w392085 ((B.w740982 ψ).F (w924615 s))) (z := σ.d.w392085 (z s)) o.symm
    (by unfold w478944; linarith) (by unfold w478944; linarith)
  rw [hz.w554839 σ ψ s, v287062.w803705, w823820, w659468,
    (σ.w939713 hg (w698657 B ψ ψ s)).2, e, (hz.w916144 σ ψ s).2]
  push_cast; linarith
def w211167 (z : OnePoint (ZMod p) → M.F) (σ : v750023 (w363837 B)) (ψ : w354910 (p := p)) : ℝ :=
  ∑ s, w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V)
theorem w612760 : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
  exact_mod_cast Fintype.card_option.trans (congrArg (· + 1) (ZMod.card p))
theorem w136143 [IsAlgClosed K] (hM : M.v296260 = 1) (σ : v750023 (w363837 B)) {u}
    (hu : (B.w740982 u).w775541) :
    w980156 (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.w392085 ((B.w740982 u).w803705 s)) = 0 := by
  refine w930638 ((w794493 σ.d).trans hM) (fun s => σ.d.w392085 ((B.w740982 u).w803705 s))
    (fun s t h => σ.w224517 (_, _) (w130504 B u h)) (n := w225675 ((B.w740982 u).w803705 OnePoint.infty))
    (fun s => by
      rw [w305770, ← sq_eq_sq₀ (w603083 _) (w603083 _), w220196, w220196]) ?_
  have hS : (B.w740982 u).S = (p - 1) * w225675 ((B.w740982 u).w803705 OnePoint.infty) := hu
  rw [← hS, w650580]
  exact w841785 hM σ.d _
theorem w199009.w370156 [IsAlgClosed K] (hM : M.v296260 = 1) (hz : w199009 B z) (σ : v750023 (w363837 B))
    {u} (hu : (B.w740982 u).w775541) :
    w980156 z ^ 2 ≤ (p + 1) * ∑ s, w225675 (z s) ^ 2 - 2 * w211167 z σ u + 2 * w225675 ((B.w740982 u).f 0) ^ 2 := by
  have h₂ := w620413 ((w794493 σ.d).trans hM) (fun s => σ.d.w392085 (z s))
    (fun s => (2 / ((p : ℝ≥0) + 1)) • σ.d.w392085 ((B.w740982 u).w803705 s))
  rw [w136143 hM σ hu, zero_add] at h₂
  set c : ℝ≥0 := 2 / ((p : ℝ≥0) + 1) with hc
  have hk : ((p : ℝ) + 1) * c = 2 := by rw [hc]; push_cast; field_simp
  have hd (s) : dist (σ.d.w392085 (z s)) (c • σ.d.w392085 ((B.w740982 u).w803705 s)) ^ 2 ≤ w225675 (z s) ^ 2 +
      c ^ 2 * (w225675 ((B.w740982 u).f 0) ^ 2 / 2) - c * w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 u).V) := by
    rw [v758105, w889675, w305770, w305770, w659468, mul_pow, w220196]
    linarith [mul_le_mul_of_nonneg_left (hz.w875756 σ u s) c.coe_nonneg]
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun s => dist (σ.d.w392085 (z s)) (c • σ.d.w392085 ((B.w740982 u).w803705 s)))
  rw [Finset.card_univ, w612760] at hcs
  calc w980156 z ^ 2 ≤ (∑ s, dist (σ.d.w392085 (z s)) (c • σ.d.w392085 ((B.w740982 u).w803705 s))) ^ 2 :=
        pow_le_pow_left₀ (w603083 _) ((w841785 hM σ.d z).trans h₂) 2
    _ ≤ (p + 1) * ∑ s, (w225675 (z s) ^ 2 + c ^ 2 * (w225675 ((B.w740982 u).f 0) ^ 2 / 2) -
        c * w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 u).V)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hd s) (by positivity))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, w612760, ← Finset.mul_sum, w211167]
      linear_combination (w225675 ((B.w740982 u).f 0) ^ 2 / 2 * ((p + 1) * c + 2) -
        ∑ s, w530770 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 u).V)) * hk
def w119097 (z : OnePoint (ZMod p) → M.F) (c : w354910 (p := p)) (σ : v750023 (w363837 B))
    (ψ : w354910 (p := p)) : ℝ :=
  w211167 z σ ψ - (p + 1) * w087324 (B.w740982 ψ) (B.w740982 c)
variable {c : w354910 (p := p)}
theorem w872124 (σ : v750023 (w363837 B)) (t : ℝ≥0) (ψ) : w119097 z c σ (ψ.smul t) = t * w119097 z c σ ψ := by
  have h := B.smul t ψ (ψ.smul t) fun _ => rfl
  have hV : (B.w740982 (ψ.smul t)).V = t • (B.w740982 ψ).V := (w736312 h).trans (w849428 t _)
  have hf : (B.w740982 (ψ.smul t)).f 0 = t • (B.w740982 ψ).f 0 := h.1
  simp only [w119097, w211167, v287062.w087324, hV, hf, w823820, w659468, w126598, ← Finset.mul_sum]
  ring
def w994276 (B : w882689 X) (z : OnePoint (ZMod p) → M.F) (c : w354910 (p := p)) : ℝ :=
  2 * ∑ s, w225675 (z s) + (p + 1) * w225675 ((B.w740982 c).f 0)
theorem w072155 : 0 ≤ w994276 B z c :=
  add_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun s _ => w603083 _))
    (mul_nonneg (by positivity) (w603083 _))
theorem w420414 (σ : v750023 (w363837 B)) (ψ ψ') :
    w119097 z c σ ψ ≤ w119097 z c σ ψ' + w994276 B z c * dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) := by
  have hV := w220261 (B.v670676 ψ ψ')
  have hs : w211167 z σ ψ ≤
      w211167 z σ ψ' + 2 * (∑ s, w225675 (z s)) * dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) := by
    rw [Finset.mul_sum, Finset.sum_mul, w211167, w211167, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    have h₁ := w366186 (σ.d.w392085 (z s)) (σ.d.w392085 (B.w740982 ψ).V) (σ.d.w392085 (B.w740982 ψ').V)
    have h₂ : dist (σ.d.w392085 (B.w740982 ψ).V) (σ.d.w392085 (B.w740982 ψ').V) ≤
        dist (B.w740982 ψ).V (B.w740982 ψ').V := by
      simpa using (w704508 σ.d).dist_le_mul (B.w740982 ψ).V (B.w740982 ψ').V
    rw [w305770] at h₁
    linarith [(abs_le.1 h₁).2, mul_le_mul_of_nonneg_left (h₂.trans hV) (w603083 (z s))]
  have hc := w366186 ((B.w740982 c).f 0) ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0)
  simp only [w119097, w994276, v287062.w087324]
  rw [w044525 ((B.w740982 ψ).f 0), w044525 ((B.w740982 ψ').f 0)]
  linarith [mul_le_mul_of_nonneg_left (abs_le.1 hc).1 (by positivity : (0 : ℝ) ≤ p + 1)]
def v475981 (B : w882689 X) (z : OnePoint (ZMod p) → M.F) (c ψ : w354910 (p := p)) (C : ℝ) : Prop :=
  ∀ σ : v750023 (w363837 B), w119097 z c σ ψ ≤ C
theorem v475981.v637389 {w652736 ψ₁ ψ C} (h : v475981 B z c w652736 C)
    (hs : w499469 (B.w740982 w652736) (B.w740982 ψ₁) (B.w740982 ψ)) (σ : v750023 (w363837 B)) :
    w119097 z c σ ψ ≤ C + w119097 z c σ ψ₁ := by
  obtain ⟨τ, hle, hV, hsplit⟩ := σ.w358266 (w013902 B ψ₁)
  have hg := w507225 B ψ₁
  have w046396 := (τ.w939713 hg (w013902 B w652736 (_, _) hg)).1
  have hN : w211167 z σ ψ ≤ w211167 z τ w652736 + w211167 z σ ψ₁ := by
    rw [w211167, w211167, w211167, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [← hV (z s), ← hsplit (z s) (B.w740982 w652736).V, ← w046396, ← w699014.w626925 hs]
    exact hle _ _
  have h₀ := h τ
  simp only [w119097, hs.w087324 (B.v670676 w652736 c) (B.v670676 ψ₁ c)] at h₀ ⊢
  linarith
theorem v475981.add {w652736 ψ₁ ψ C₀ C₁} (h₀ : v475981 B z c w652736 C₀) (h₁ : v475981 B z c ψ₁ C₁)
    (hs : w499469 (B.w740982 w652736) (B.w740982 ψ₁) (B.w740982 ψ)) : v475981 B z c ψ (C₀ + C₁) := fun σ =>
  (h₀.v637389 hs σ).trans (by linarith [h₁ σ])
theorem v475981.w586441 {ψ ψ' C ρ} (h : v475981 B z c ψ' C)
    (hρ : dist ((B.w740982 ψ).f 0) ((B.w740982 ψ').f 0) ≤ ρ) :
    v475981 B z c ψ (C + w994276 B z c * ρ) := fun σ =>
  (w420414 σ ψ ψ').trans (add_le_add (h σ) (mul_le_mul_of_nonneg_left hρ w072155))

end w357961.w080701.w699014
