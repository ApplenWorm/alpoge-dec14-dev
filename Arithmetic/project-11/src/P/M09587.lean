import P.M39105
import P.M03906

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

section Constants
variable {Ω : Type} [Field Ω] [Algebra w340002 Ω]

private lemma w438087 (v : w877358 Ω) (a : w340002) : v.1 (algebraMap w340002 Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (v.2.2 a h).le

private lemma v827835 (v : w877358 Ω) {n : ℕ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap w340002 Ω)]
  exact v.2.2 _ (Nat.cast_ne_zero.2 hn)

private lemma v540452 (v : w877358 Ω) {n : ℤ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_intCast (algebraMap w340002 Ω)]
  exact v.2.2 _ (Int.cast_ne_zero.2 hn)

private lemma w778314 {v : w877358 Ω} {e : ℕ} {j : ℤ} {s g : Ω} (he : e ≠ 0)
    (hs : v.1 s = exp (-e : ℤ)) (h : v.1 (e * s * g) = exp (-j)) : v.1 g = exp (e - j) := by
  rw [map_mul, map_mul, v827835 v he, one_mul, hs] at h
  calc v.1 g = exp (e : ℤ) * (exp (-e : ℤ) * v.1 g) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (e - j) := by rw [h, ← exp_add, sub_eq_add_neg]

end Constants

private lemma w141355 {α β : Type} [Add α] (f : α → β → α)
    (hf : ∀ u u' p, f (u + u') p = f u p + f u' p)
    (l : List β) (w w' : α) : l.foldl f (w + w') = l.foldl f w + l.foldl f w' := by
  induction l generalizing w w' with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

private lemma w426202 {α β γ : Type} [SMul γ α] (f : α → β → α) (a : γ)
    (hf : ∀ u p, f (a • u) p = a • f u p) (l : List β) (w : α) :
    l.foldl f (a • w) = a • l.foldl f w := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

namespace w569116
variable {Ω : Type} [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω)

def w825250 : Set (w877358 Ω) := {v | ∃ b e, C.Over v b e ∧ 2 ≤ e}

theorem w132011 (ρ : Ω) (N M : ℕ) (w w' : Ω) :
    C.v407508 ρ N M (w + w') = C.v407508 ρ N M w + C.v407508 ρ N M w' := by
  refine w141355 _ (fun u u' p => ?_) _ w w'
  rw [map_add]
  ring

theorem w207192 (ρ : Ω) (N M : ℕ) (a : w340002) (w : Ω) :
    C.v407508 ρ N M (a • w) = a • C.v407508 ρ N M w := by
  refine w426202 _ a (fun u p => ?_) _ w
  rw [C.d.map_smul]
  simp only [Algebra.smul_def]
  ring

theorem w398225 {v : w877358 Ω} (w573381 : v.1 C.t ≤ 1) {f : Ω}
    (hf : IsIntegral (Algebra.adjoin w340002 {C.t}) f) : v.1 f ≤ 1 := by
  have hA : ∀ x ∈ Algebra.adjoin w340002 {C.t}, v.1 x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.1 h]; exact w573381
    | algebraMap r => exact w438087 v r
    | add x y _ _ hx hy => exact v.1.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let φ : Algebra.adjoin w340002 {C.t} →+* v.1.integer :=
    { toFun := fun x => ⟨x, hA x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (Valuation.integer.integers v.1).mem_of_integral (hf.map_of_comp_eq φ (RingHom.id Ω) rfl)

theorem w116721 (w114902 : w626652) {v : w877358 Ω} {b : w340002} {e : ℕ}
    (w573381 : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) : v.1 (C.d f) ≤ exp (e - 1 : ℤ) := by
  have : w563048.V.w523590 w340002 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  obtain ⟨a, ha⟩ := w563048.V.w143300 (k := w340002) (F := Ω) v hf
  have w959680 : C.d (f - algebraMap w340002 Ω a) = C.d f := by rw [map_sub, C.d.map_algebraMap, sub_zero]
  rcases eq_or_ne (f - algebraMap w340002 Ω a) 0 with h0 | h0
  · rw [← w959680, h0, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v.1 (f - algebraMap w340002 Ω a) = exp (-j) :=
    ⟨-log (v.1 (f - algebraMap w340002 Ω a)), by rw [neg_neg, exp_log ((_root_.map_ne_zero _).2 h0)]⟩
  have hj1 : 1 ≤ j := by
    have h := ha
    rw [hj, ← exp_zero, exp_lt_exp] at h
    omega
  have w462557 : v.1 ((j : Ω) * (f - algebraMap w340002 Ω a)) = v.1 (f - algebraMap w340002 Ω a) := by
    rw [map_mul, v540452 v (by omega), one_mul]
  have h2 : v.1 (e * (C.t - algebraMap w340002 Ω b) * C.d (f - algebraMap w340002 Ω a)) = exp (-j) := by
    rw [← hj, ← w462557]
    apply Valuation.map_eq_of_sub_lt
    rw [w462557]
    exact w114902 Ω C v b e j _ w573381 hj
  rw [w959680] at h2
  rw [w778314 w573381.1.ne' w573381.2 h2, exp_le_exp]
  omega

theorem w084560 (w114902 : w626652) {v : w877358 Ω} {b : w340002} {e : ℕ}
    (w573381 : C.Over v b e) {f : Ω} (hf : v.1 f = exp (-1 : ℤ)) :
    v.1 (C.d f) = exp (e - 1 : ℤ) := by
  have w462557 : v.1 (((1 : ℤ) : Ω) * f) = v.1 f := by rw [Int.cast_one, one_mul]
  have h2 : v.1 (e * (C.t - algebraMap w340002 Ω b) * C.d f) = exp (-1 : ℤ) := by
    rw [← hf, ← w462557]
    apply Valuation.map_eq_of_sub_lt
    rw [w462557]
    exact w114902 Ω C v b e 1 f w573381 hf
  exact w778314 w573381.1.ne' w573381.2 h2
end w569116

theorem w983028 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (v : w877358 Ω)
    (x z : Ω) (k : ℤ) (hx : v.1 x = exp k) : {c : w340002 | v.1 (x + c • z) < exp k}.Subsingleton := by
  intro c₁ h₁ c₂ h₂
  have h₁' : v.1 (x + c₁ • z) < exp k := h₁
  have h₂' : v.1 (x + c₂ • z) < exp k := h₂
  by_contra w713276
  have hz : v.1 z < exp k := by
    have h := Valuation.map_sub_lt v.1 h₁' h₂'
    rwa [add_sub_add_left_eq_sub, ← sub_smul, Algebra.smul_def, map_mul,
      v.2.2 _ (sub_ne_zero.2 w713276), one_mul] at h
  have hc : v.1 (c₁ • z) < exp k := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (w438087 v c₁)).trans_lt hz
  have h := Valuation.map_sub_lt v.1 h₁' hc
  rw [add_sub_cancel_right, hx] at h
  exact lt_irrefl _ h

section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : v827334 K δ Λ) (i : K →+* w340002)
  {Ω : Type} [Field Ω] [Algebra w340002 Ω] (C : w569116 Ω) (y : Ω)

theorem v827334.w929658 (hg : M.w597018 i C y) :
    IsIntegral (Algebra.adjoin w340002 {C.t}) y := by
  let φ : 𝓞 K →+* Algebra.adjoin w340002 {C.t} :=
    (algebraMap w340002 (Algebra.adjoin w340002 {C.t})).comp (i.comp (algebraMap (𝓞 K) K))
  let ψ : (𝓞 K)[X] →+* Algebra.adjoin w340002 {C.t} :=
    eval₂RingHom φ ⟨C.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hψ : (algebraMap (Algebra.adjoin w340002 {C.t}) Ω).comp ψ =
      eval₂RingHom (((algebraMap w340002 Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, φ]) (by simp [ψ])
  refine ⟨M.g.map ψ, M.monic.map ψ, ?_⟩
  rw [eval₂_map, hψ]
  exact hg.1

theorem v827334.w726426 (hg : M.w597018 i C y) : 1 ≤ C.v838020 ∧ C.v838020 ≤ δ := by
  obtain ⟨h0, -, hd⟩ := hg
  refine ⟨?_, hd ▸ M.degree⟩
  rw [hd, Nat.one_le_iff_ne_zero]
  intro h
  rw [eq_one_of_monic_natDegree_zero M.monic h] at h0
  simp [v080867] at h0

theorem v827334.w875465 (w887421 : w993289) (hU : w970938) (hg : M.w597018 i C y) :
    C.w825250.Finite ∧ C.w825250.ncard ≤ 2 * δ ^ 4 := by
  classical
  have hφ : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp RingOfIntegers.coe_injective
  have hP : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 M.ne_zero
  set S := (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots.toFinset with w677583
  have hS : S.card ≤ 2 * δ ^ 3 := by
    have hΔ : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
    calc S.card ≤ Multiset.card (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).natDegree := card_roots' _
      _ ≤ M.Δ.natDegree := natDegree_map_le
      _ ≤ 2 * δ ^ 3 := hΔ
  have hsub : C.w825250 ⊆ ⋃ b ∈ S, {v | ∃ e, C.Over v b e} := by
    rintro v ⟨b, e, w573381, he⟩
    have hb := (hU K δ Λ M i Ω C y v b e hg w573381 he).1
    refine Set.mem_biUnion (x := b) ?_ ⟨e, w573381⟩
    rw [w677583, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map]
    simpa [v080867] using hb
  have w423081 : ∀ b, {v | ∃ e, C.Over v b e}.encard ≤ δ := fun b =>
    ((w887421 Ω C).2.2.1 b).trans (by exact_mod_cast (M.w726426 i C y hg).2)
  have w262127 : C.w825250.encard ≤ (2 * δ ^ 4 : ℕ) :=
    calc C.w825250.encard ≤ (⋃ b ∈ S, {v | ∃ e, C.Over v b e}).encard := Set.encard_le_encard hsub
      _ ≤ ∑ b ∈ S, {v | ∃ e, C.Over v b e}.encard := S.set_encard_biUnion_le _
      _ ≤ ∑ _b ∈ S, (δ : ℕ∞) := Finset.sum_le_sum fun b _ => w423081 b
      _ = (S.card * δ : ℕ) := by simp
      _ ≤ (2 * δ ^ 4 : ℕ) := by
        have h : S.card * δ ≤ 2 * δ ^ 4 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
        exact_mod_cast h
  have hfin := Set.finite_of_encard_le_coe w262127
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at w262127
  exact_mod_cast w262127
end

end w403962.w578840
