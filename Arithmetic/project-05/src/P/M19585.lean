import P.M71359
import P.M41383

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {n r : ℕ} {F : Type} [Field F] [NumberField F]
  {Z ι σ : Type} [Fintype Z] [Fintype ι] [Fintype σ] [DecidableEq σ] {f : σ → ι} {R : ι →
    MvPolynomial (Z ⊕ ι) ℤ}
  {z : Z → F}

omit [NumberField F] in
private theorem w618384 [DecidableEq Z] {A : Finset Z} {G : Z → MvPolynomial Z ℤ}
    (hz : v114827 (Subtype.val : A → Z) G z) {G' : MvPolynomial A ℤ}
      (h0 : aeval (z ∘ Subtype.val) G' = 0) {s : A}
    (hs : aeval (z ∘ Subtype.val) (pderiv s G') ≠ 0) :
    v114827 (Subtype.val : A.erase s → Z) (update G s (rename Subtype.val G')) z where
  zero l hl := by
    by_cases hls : l = s
    · rw [hls, update_self, aeval_rename, h0]
    · rw [update_of_ne hls]
      exact hz.zero l (by simpa [hls] using hl)
  unique w hw0 hw := by
    have h1 : ∀ t : A, t ≠ s → w t = 0 := fun t ht =>
      hw0 ⟨t, Finset.mem_erase.2 ⟨fun h => ht (Subtype.ext h), t.2⟩⟩
    have h2 := hw s (by simp)
    rw [update_self, w172535, v739766, Finset.sum_eq_single s (fun t _ ht => by
      simp [h1 t ht]) (by simp)] at h2
    refine hz.unique w (fun t => ?_) fun l hl => ?_
    · by_cases ht : t = s
      · exact ht ▸ (mul_eq_zero.1 h2).resolve_right hs
      · exact h1 t ht
    · have w403622 : l ∉ A := by simpa using hl
      rw [← update_of_ne (fun     h : l = s => w403622 (h ▸ s.2)) (rename Subtype.val G') G]
      exact hw l (by simp [w403622])

private theorem w348599 (h : w299671 e C) (hf : Injective f) {P : Set (ι →
    F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, v114827 f (fun b => v288850 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, v359387 f (fun b => v288850 z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (w349835 v))
    {T : ℕ} (hd : v527894 r T f P) (t : ℕ) :
    ∀ (n : ℕ) (A : Finset Z) (G : Z → MvPolynomial Z ℤ), A.card < t →
      Fintype.card Z + r * Fintype.card ι ≤ n →
      r ≤ n → (∀ b ∉ range f, v721114 Sum.isLeft n (R b)) → (∀ i ∉ A, v721114 (fun _ => ()) n (G i)) →
      v114827 (Subtype.val : A → Z) G z → (v791119 e)^[t] n ≤ T →
      r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
        (∑ m ∈ Finset.range T, C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  induction t with
  | zero => exact fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)
  | succ t ih =>
  intro n A G hA hn hr hR hG hz hT
  have hT' : v791119 e n ≤ T := (w427106 e t _).trans hT
  have hs : n ≤ v791119 e n := w427106 e 1 n
  by_cases hc : ∃ H : MvPolynomial (A ⊕ Fin r × σ) ℤ, H ≠ 0 ∧ v721114 v108763 (e n) H ∧
    v288850 (z ∘ Subtype.val) H = 0
  · obtain ⟨H, h0, hH, w333658⟩ := hc
    obtain ⟨G₀, h1, h2, h3⟩ := w124884 h0
      (by simpa using w723486 (β' :=
        fun _ => ()) (fun _ => ()) (fun _ => rfl) injective_id hH) w333658
    obtain ⟨G', h4, h5, s, w911673⟩ := w677534 h1 h2 h3
    refine ih (v791119 e n) _ _ (by
      have := Finset.card_erase_lt_of_mem s.2; omega) (hn.trans hs) (hr.trans hs)
      (fun b hb => w920146 (hR b hb) hs) (fun i hi => ?_) (w618384 hz h5 w911673) hT
    by_cases his : i = s
    · rw [his, update_self]
      exact w723486 (fun _ => ()) (fun _ => rfl) Subtype.val_injective
        (w920146 h4 ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
    · rw [update_of_ne his]
      exact w920146 (hG i (by simpa [his] using hi)) hs
  have w142865 : Fintype.card A ≤ Fintype.card Z := Fintype.card_subtype_le _
  obtain ⟨S, hS, hmem⟩ := w614806 (ι := A ⊕ Fin r × σ) (n := n) (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (add_le_add w142865 (Nat.mul_le_mul_left r (Fintype.card_le_of_injective f hf))).trans hn)
      (e n)
  obtain ⟨x, hx, w713276⟩ :=
    hd ((S.filter fun H => H ≠ 0 ∧ v721114 v108763 (e n) H).image (v288850 (z ∘ Subtype.val)))
    (by
      refine (Finset.sum_le_card_nsmul _ _ (e n) (Finset.forall_mem_image.2 fun H hH =>
        (w575287 _ H).trans (Finset.mem_filter.1 hH).2.2.2.1)).trans (le_trans ?_ hT')
      refine (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_filter_le _ _).trans hS))).trans ?_
      rw [mul_comm]
      exact Nat.le_add_left _ _)
    (Finset.forall_mem_image.2 fun H hH => have := (Finset.mem_filter.1 hH).2
      ⟨fun h0 => hc ⟨H, this.1, this.2, h0⟩, w011285.v288850 _ this.2.1⟩)
  obtain ⟨H, h0, hH, w333658⟩ | ⟨v, w573381, hI⟩ := w617106 h hf Subtype.val_injective hn
    (fun i hi => hG i (by simpa using hi)) hR hz fun j => (hP _ (hx j)).1
  · exact absurd w333658 (w713276 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hmem H hH.2.1 hH.2.2,
      h0, hH⟩)))
  have h1 : r * η + Fintype.card σ * ∑ j, logHeight (x j) ≤ ∑ j, logHeight (w349835 (v j)) := by
    simpa [Finset.sum_add_distrib, Finset.mul_sum] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hP _ (hx j)).2.2 _ (w573381 j)
  have h2 : ∑ j, logHeight (x j) ≤ r * μ := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ μ fun j _ => (hP _ (hx j)).2.1
  have h3 : 0 ≤ logHeight z := logHeight_nonneg z
  have h4 : (1 / (n + 1) : ℝ) * (logHeight z + ∑ j, logHeight (x j)) ≤ logHeight z + μ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hr) hμ,
      mul_nonneg h3 (Nat.cast_nonneg (α := ℝ) n)]
  have h5 : 0 ≤ 1 + Real.log |(discr F : ℝ)| :=
    add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F)))
  have w911673 : C n (finrank ℚ F) ≤ ∑ m ∈ Finset.range T, C m (finrank ℚ F) :=
    Finset.single_le_sum (f := fun m => C m (finrank ℚ F)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (lt_of_lt_of_le (by unfold v791119; omega) hT'))
  nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 w911673) h5,
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 w142865) h3]

theorem w053969 (h : w299671 e C) (hf : Injective f)
    (hn : Fintype.card Z + r * Fintype.card ι ≤ n) (hr : r ≤ n)
    (hR : ∀ b ∉ range f, v721114 Sum.isLeft n (R b)) {P : Set (ι → F)} {η μ : ℝ} (hμ : 0 ≤ μ)
    (hP : ∀ x ∈ P, v114827 f (fun b => v288850 z (R b)) x ∧ logHeight x ≤ μ ∧
      ∀ v, v359387 f (fun b => v288850 z (R b)) x v →
        η + Fintype.card σ * logHeight x ≤ logHeight (w349835 v))
    (hd : v527894 r (bound e n) f P) :
    r * η ≤ (Fintype.card Z + 1) * logHeight z + μ +
      (∑ m ∈ Finset.range (bound e n), C m (finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) :=
  w348599 h hf hμ hP hd (n + 1) n Finset.univ 0
    (Nat.lt_succ_of_le (le_self_add.trans hn)) hn hr hR
    (fun i hi => absurd (Finset.mem_univ i) hi) ⟨fun _ _ => map_zero _, fun _ hw _ =>
      funext fun i => hw ⟨i, Finset.mem_univ i⟩⟩ le_rfl

end w974679

section

open w403962.v724242 w403962.w732699
namespace w595962

open Matrix NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (w882018 (Fin g)))

def w463289 (q : ℕ) (F : w340506 (Fin g) → ℂ) : Prop :=
  w547856 Ω q F ∧ ∀ l ∈ L, w360844 q (w940000 l) F = F

noncomputable def v412643 (r : ℕ) (t : w882018 (Fin g)) (a : w340506 (Fin g)) : ℂ :=
  w360844 1 (w940000 t) (w498431 Ω) ((r : ℝ) • a)

variable {L}

def w492574 (u : AddMonoid.End (w882018 (Fin g) ⧸ L)) (n : ℕ) (a a' : w882018 (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : w882018 (Fin g)) = ((n : ℚ)⁻¹ • a' : w882018 (Fin g))

def w276763 (σ : RingAut ℂ) (u : AddMonoid.End (w882018 (Fin g) ⧸ L))
    (F F' : w340506 (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', w492574 u n a a' → σ (F (w940000 a)) = F' (w940000 a')

end

structure w544855 (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (w882018 (Fin g))
  action : Γ →* AddMonoid.End (w882018 (Fin g) ⧸ lattice)
  w499241 : w021954 Ω
  ne_zero : k ≠ 0
  le : lattice ≤ w429632 _
  exponent : ∀ l ∈ w429632 _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', w492574 (action σ) n a a' → w492574 (action σ) n b b' →
    σ.1 (w244397 (w126535 a b : ℚ)) = w244397 (w126535 a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', w463289 Ω lattice (r ^ 2) F ∧
    w463289 Ω lattice (r ^ 2) F' ∧
    w276763 σ.1 (action σ) F F'

namespace w544855

variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : w544855 g k Γ)

def v144756 : Set (w882018 (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def w948751 (r : ℕ) : Prop := ∀ F, w463289 X.Ω X.lattice (r ^ 2) F →
  (∀ a : w882018 (Fin g), (a : w882018 (Fin g) ⧸ X.lattice) ∈ X.v144756 →
    F (w940000 a) = 0) → F = 0

structure w826904 (p : w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    w635763 X.Ω (w940000 (p a)) = N *ᵥ w635763 X.Ω (w940000 a)
  adjoint : ∀ a b, w126535 (p a) b = w126535 a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  w050415 : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end w544855

def w941755 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : w158202) [NumberField K] (A : w440208 K),
  w752377 A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : w544855 (8 * w752377 A) 1 Γ),
    Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : w620177 A | IsOfFinAddOrder P ∧ ∀ s : w115993 K,
      s • P = P}.encard ≤ X.v144756.encard

def w482153 : Prop := ∀ g Γ (X : w544855 g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : w544855 (g * Γ.index) 1 ⊤, X.v144756.encard ≤ Y.v144756.encard

def w470843 : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : w544855 g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.w948751 r → ∃ p, X.w826904 p (H t).factorial ∧
    ∀ y ∈ X.v144756, ∃ a, (H t).factorial • y = (p a : w882018 (Fin g))

def w436017 : Prop := ∀ g k c Γ (X : w544855 g k Γ) p, c ≠ 0 → X.w826904 p c →
  ∃ g' < g, ∃ Y : w544855 g' (k * k * c) Γ,
    {y ∈ X.v144756 | ∃ a, y = (p a : w882018 (Fin g))}.encard ≤ Y.v144756.encard

end w595962

end
