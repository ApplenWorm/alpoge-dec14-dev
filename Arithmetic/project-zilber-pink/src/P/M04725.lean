import Mathlib
import P.M61624

set_option autoImplicit false
noncomputable section
namespace w581521.w608183
open Matrix
open L (w954675)

section gen
variable {n : ℕ} {L : w148367 n} {K : Type} [Field K] {v : Val K}

theorem w397612 {A B : w427199 n K} (h : ∀ y, A *ᵥ y = B *ᵥ y) : A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simpa [Matrix.toLin'_apply] using h y)

theorem w456729 {ι κ : Type} {r s : ℝ} {A : Matrix ι κ K} (h : w779333 v r A) (e : r ≤ s) : w779333 v s A :=
  fun i j => (h i j).trans e
theorem w762555 {ι : Type} {r s : ℝ} {x : ι → K} (h : v080436 v r x) (e : r ≤ s) : v080436 v s x := fun i => (h i).trans e
theorem w092959 {ι : Type} {r : ℝ} {x y : ι → K} (a : v080436 v r x) (b : v080436 v r y) : v080436 v r (x - y) := by
  rw [sub_eq_add_neg]; exact v080436.add a fun i => by simpa using b i
theorem w511512 {ι : Type} {r : ℝ} (h : 0 ≤ r) : v080436 v r (0 : ι → K) := fun i => by simpa using h

theorem w250258 {h y : w295602 n K} {i : ℤ} : y ∈ wt L h i ↔ ad L K h *ᵥ y = (i : K) • y := by
  simp [wt, Module.End.mem_eigenspace_iff]

theorem w103552 {h y : w295602 n K} {i j : ℤ} (hj : j ≤ i) (hy : y ∈ wt L h j) : y ∈ lo L h i :=
  (le_iSup₂ (f := fun j (_ : j ≤ i) => wt L h j) j hj) hy

theorem w582904 {h : w295602 n K} {M : w427199 n K} (hM : M * ad L K h = ad L K h * M) {j : ℤ} {y : w295602 n K}
    (hy : y ∈ wt L h j) : M *ᵥ y ∈ wt L h j := by
  rw [w250258] at *
  rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hy, mulVec_smul]

theorem w651769 {h : w295602 n K} {M : w427199 n K} (hM : M * ad L K h = ad L K h * M) (i : ℤ) {y : w295602 n K}
    (hy : y ∈ lo L h i) : M *ᵥ y ∈ lo L h i := by
  have : lo L h i ≤ (lo L h i).comap M.mulVecLin := iSup₂_le fun j hj z hz => by
    simp only [Submodule.mem_comap, Matrix.mulVecLin_apply]
    exact w103552 hj (w582904 hM hz)
  exact this hy

theorem w566928 {c : ℕ} {h : w295602 n K} (hz : w873665 L c h) {A B : w427199 n K}
    (e : ∀ i ∈ Set.Icc (-c : ℤ) c, ∀ y ∈ wt L h i, A *ᵥ y = B *ᵥ y) : A = B := by
  apply w397612
  intro y
  have hle : (⨆ i ∈ Set.Icc (-c : ℤ) c, wt L h i) ≤ LinearMap.ker (A - B).mulVecLin :=
    iSup₂_le fun i hi z hz => by simp [sub_mulVec, e i hi z hz]
  have : y ∈ LinearMap.ker (A - B).mulVecLin := hle (by unfold w873665 at hz; rw [hz]; exact Submodule.mem_top)
  simpa [sub_mulVec, sub_eq_zero] using this

theorem w048157 {c c' : ℕ} {h : w295602 n K} (hz : w873665 L c h) (hc : c ≤ c') : w873665 L c' h := by
  unfold w873665 at *
  exact top_unique (hz.symm.le.trans (biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩))

theorem w601580 {z : w427199 n K} (hz : z ∈ w481399 L K) (a : w295602 n K) : ad L K (z *ᵥ a) = z * ad L K a := w397612 fun y => by
  have hz' : ∀ x, z * ad L K x = ad L K x * z := hz
  rw [w581521.L.w605519, mulVec_mulVec, ← hz' y, ← mulVec_mulVec, w581521.L.w605519 y a, mulVec_neg, neg_neg, mulVec_mulVec]

theorem w852756 {g : GL (Fin n) K} (h : g ∈ G L K) : (w954675 L g.1 ∧ w954675 L g⁻¹.1) ∧
    (∀ z ∈ w481399 L K, z * g.1 = g.1 * z) ∧ (∀ z ∈ w481399 L K, z * g⁻¹.1 = g⁻¹.1 * z) := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have a := (Submonoid.mem_units_iff _ _).1 h1
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a, fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem w343766 {S : Set (w427199 n K)} {g : GL (Fin n) K} (h : g ∈ v888293 S) :
    (∀ z ∈ S, z * g.1 = g.1 * z) ∧ (∀ z ∈ S, z * g⁻¹.1 = g⁻¹.1 * z) := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact ⟨fun z hz => Submonoid.mem_centralizer_iff.1 b.1 z hz, fun z hz => Submonoid.mem_centralizer_iff.1 b.2 z hz⟩

theorem w501098 {S T : Set (w427199 n K)} (hST : S ⊆ T) {g : GL (Fin n) K} (h : g ∈ v888293 T) : g ∈ v888293 S := by
  have b := (Submonoid.mem_units_iff _ _).1 h
  exact (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.centralizer_le hST b.1, Submonoid.centralizer_le hST b.2⟩

theorem w370204 {x : w295602 n K} {g : GL (Fin n) K} (h : g ∈ v817048 x) : g.1 *ᵥ x = x ∧ g⁻¹.1 *ᵥ x = x :=
  (Submonoid.mem_units_iff _ _).1 h

theorem w814451 {r : ℝ} {g : GL (Fin n) K} (h : g ∈ w943703 L v r) : g ∈ G L K ∧ w779333 v 1 g.1 ∧ w779333 v 1 g⁻¹.1 := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 h
  have b := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨h1, b.1.1, b.2.1⟩

theorem w419229 {h : w295602 n K} {r : ℝ} {g : GL (Fin n) K} (hg : g ∈ w646443 L v h r) : ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s →
    v080436 v s x → ∃ y ∈ lo L h i, v080436 v s y ∧ v080436 v (|r| * s) (g.1 *ᵥ x - y) := ((Submonoid.mem_units_iff _ _).1 hg).1.2

end gen

section w689536
variable {l : ℕ} [Fact l.Prime]
theorem w303410 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem w937898 : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le
theorem w052588 (β : ℕ) : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_pow₀ w937898
end w689536

section w883369
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w251621 : ad L ℚ_[l] d.x = d.e₁ * ad L ℚ_[l] d.x := by
  conv_lhs => rw [← d.cut.2.2.2.1]
  exact w601580 d.cut.1 d.x

theorem w232759 {y : w295602 n ℚ_[l]} (hy : d.e₁ *ᵥ y = 0) : y ∈ wt L d.x 0 := by
  rw [w250258]
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [w251621 d, hc, ← mulVec_mulVec, hy, mulVec_zero]; simp

theorem w959474 : ad L ℚ_[l] d.x * ad L ℚ_[l] d.h' = ad L ℚ_[l] d.h' * ad L ℚ_[l] d.x := by
  have h0 : ad L ℚ_[l] d.x *ᵥ d.h' = 0 := by simpa [w250258] using w232759 d d.cut.2.2.2.2
  have := w581521.L.w343292 (L := L) d.x d.h'
  rw [h0, w581521.L.w611040] at this
  exact sub_eq_zero.1 this.symm

theorem w975470 : ad L ℚ_[l] d.h' * d.e₁ = 0 := by
  have hc : ∀ x, d.e₁ * ad L ℚ_[l] x = ad L ℚ_[l] x * d.e₁ := d.cut.1
  rw [← hc, ← w601580 d.cut.1, d.cut.2.2.2.2, w581521.L.w611040]

theorem w481461 {i : ℤ} {y : w295602 n ℚ_[l]} (hy : y ∈ wt L d.x i) : d.t₀.1 *ᵥ y = (l : ℚ_[l]) ^ ((a : ℤ) * i) • y :=
  d.tt.2.2 i y hy

theorem w212911 {i : ℤ} {y : w295602 n ℚ_[l]} (hy : y ∈ wt L d.x i) :
    d.t₀⁻¹.1 *ᵥ y = (l : ℚ_[l]) ^ (-((a : ℤ) * i)) • y := by
  have h1 : d.t₀⁻¹.1 *ᵥ (d.t₀.1 *ᵥ y) = y := by rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
  rw [w481461 d hy, mulVec_smul] at h1
  conv_rhs => rw [← h1]
  rw [smul_smul, _root_.zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ w303410), one_smul]

theorem w497147 {M : w427199 n ℚ_[l]} (hM : M * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * M) :
    Commute d.t₀.1 M ∧ Commute d.t₀⁻¹.1 M := by
  constructor <;> refine w566928 d.ty.1.w084346.2.1 fun i _ y hy => ?_ <;> rw [← mulVec_mulVec, ← mulVec_mulVec]
  · rw [w481461 d (w582904 hM hy), w481461 d hy, mulVec_smul]
  · rw [w212911 d (w582904 hM hy), w212911 d hy, mulVec_smul]

theorem w359268 : d.t₀.1 * (1 - d.e₁) = 1 - d.e₁ ∧ d.t₀⁻¹.1 * (1 - d.e₁) = 1 - d.e₁ := by
  have hk : ∀ y, (1 - d.e₁) *ᵥ y ∈ wt L d.x 0 := fun y => w232759 d (by
    rw [mulVec_mulVec, mul_sub, mul_one, d.cut.2.1, sub_self, zero_mulVec])
  constructor <;> refine w397612 fun y => ?_ <;> rw [← mulVec_mulVec]
  · rw [w481461 d (hk y)]; simp
  · rw [w212911 d (hk y)]; simp

end w883369

section w390667
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

variable (L) in
def w485211 (l β w661683 c : ℕ) [Fact l.Prime] : Prop := ∀ h, w873665 L c h → v080436 (w972854 l) ((l : ℝ) ^ β) h → ∀ S : Set ℤ,
  ∃ π ∈ Algebra.adjoin ℚ {ad L ℚ_[l] h}, w779333 (w972854 l) (((l : ℝ) ^ β) ^ w661683) π ∧
    ∀ i, ∀ y ∈ wt L h i, (i ∈ S → π *ᵥ y = y) ∧ (i ∉ S → π *ᵥ y = (0 : w295602 n ℚ_[l]))

theorem w633755 {w661683 : ℕ} (hg : w485211 L l β w661683 c) : ∃ π : ℤ → w427199 n ℚ_[l], ∀ i,
    π i ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x} ∧ w779333 (w972854 l) (((l : ℝ) ^ β) ^ w661683) (π i) ∧
    ∀ j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0) := by
  have hc : n + 2 ≤ c := d.ok.1.1
  have hz : w873665 L c d.x := w048157 d.ty.1.w084346.2.1 (by omega)
  have hb : v080436 (w972854 l) ((l : ℝ) ^ β) d.x := d.w236842.1 d.x (by simp)
  choose π hπ using fun i : ℤ => hg d.x hz hb {i}
  exact ⟨π, fun i => ⟨(hπ i).1, (hπ i).2.1, fun j y hy =>
    ⟨fun e => ((hπ i).2.2 j y hy).1 (by simp [e]), fun e => ((hπ i).2.2 j y hy).2 (by simpa using e)⟩⟩⟩

theorem w978442 (π : ℤ → w427199 n ℚ_[l]) (hπ : ∀ i j, ∀ y ∈ wt L d.x j, (j = i → π i *ᵥ y = y) ∧ (j ≠ i → π i *ᵥ y = 0))
    (f : ℤ → ℚ_[l]) {M : w427199 n ℚ_[l]} (hM : ∀ j, ∀ y ∈ wt L d.x j, M *ᵥ y = f j • y) :
    M = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, f i • π i := by
  refine w566928 d.ty.1.w084346.2.1 fun j hj y hy => ?_
  rw [hM j y hy, Matrix.sum_mulVec, Finset.sum_eq_single j]
  · rw [smul_mulVec, (hπ j j y hy).1 rfl]
  · intro i _ hij; rw [smul_mulVec, (hπ i j y hy).2 (Ne.symm hij), smul_zero]
  · intro hj'; exact absurd (Finset.mem_Icc.2 (by simpa using hj)) hj'

theorem w230775 {ι : Type} (s : Finset ι) (f : ι → ℚ_[l]) (π : ι → w427199 n ℚ_[l]) {R r : ℝ} (hR : 0 ≤ R)
    (hr : 0 ≤ r) (hf : ∀ i ∈ s, ‖f i‖ ≤ R) (hπ : ∀ i ∈ s, w779333 (w972854 l) r (π i)) :
    w779333 (w972854 l) (R * r) (∑ i ∈ s, f i • π i) := fun p q => by
  rw [Matrix.sum_apply]
  exact v660036 s (mul_nonneg hR hr) fun i hi => by
    rw [Matrix.smul_apply, smul_eq_mul]
    exact (map_mul _ _ _).trans_le (mul_le_mul (hf i hi) (hπ i hi p q) ((w972854 l).ν.nonneg _) hR)

theorem w954949 {i : ℤ} (hi : i ∈ Finset.Icc (-2 : ℤ) 2) (s : ℤ) (hs : s = (a : ℤ) * i ∨ s = -((a : ℤ) * i)) :
    ‖(l : ℚ_[l]) ^ s‖ ≤ ((l : ℝ) ^ a) ^ 2 := by
  rw [Padic.norm_p_zpow, ← pow_mul, ← zpow_natCast]
  apply zpow_le_zpow_right₀ w937898
  have := Finset.mem_Icc.1 hi
  have ha : (0 : ℤ) ≤ a := by positivity
  push_cast
  rcases hs with rfl | rfl <;> nlinarith

theorem w294913 {w661683 : ℕ} (hg : w485211 L l β w661683 c) :
    w779333 (w972854 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ w661683) d.t₀.1 ∧
    w779333 (w972854 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ w661683) d.t₀⁻¹.1 := by
  obtain ⟨π, hπ⟩ := w633755 d hg
  have hs := w978442 d π (fun i j y hy => (hπ i).2.2 j y hy)
  refine ⟨?_, ?_⟩
  · rw [hs (fun i => (l : ℚ_[l]) ^ ((a : ℤ) * i)) (fun j y hy => w481461 d hy)]
    exact w230775 _ _ _ (by positivity) (by positivity) (fun i hi => w954949 hi _ (Or.inl rfl))
      (fun i _ => (hπ i).2.1)
  · rw [hs (fun i => (l : ℚ_[l]) ^ (-((a : ℤ) * i))) (fun j y hy => w212911 d hy)]
    exact w230775 _ _ _ (by positivity) (by positivity) (fun i hi => w954949 hi _ (Or.inr rfl))
      (fun i _ => (hπ i).2.1)

theorem w185096 {C : ℕ} {k : w872068 n l} (hk : k ∈ d.P C) : k ∈ w943703 L (w972854 l) ((l : ℝ) ^ (C * β))⁻¹ ∧ k ∈ v888293 {d.e, w.1} ∧
    k ∈ w646443 L (w972854 l) d.h' ((l : ℝ) ^ (a + C * β))⁻¹ ∧ k ∈ v817048 (d.x - d.e *ᵥ d.x) := by
  simp only [w449706.P, Subgroup.mem_inf] at hk
  exact ⟨hk.1.1.1.1, hk.1.1.1.2, hk.2, hk.1.1.2⟩

theorem w676588 {κ : w872068 n l} (hκ : κ ∈ d.K') :
    κ ∈ w943703 L (w972854 l) ‖(3 : ℚ_[l])‖ ∧ κ ∈ w646443 L (w972854 l) d.h' ((l : ℝ) ^ a)⁻¹ := Subgroup.mem_inf.1 hκ

theorem w036934 : t ∈ G L ℚ_[l] ∧ t.1 *ᵥ d.h' = d.h' := by
  have h1 := Subgroup.mem_inf.1 d.tt.1
  have h2 : t ∈ v888293 {δ.1} := w501098 (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) h1.2
  exact ⟨h1.1, (w370204 (Subgroup.mem_inf.1 ((d.ww.2.2 t h1.1).2.1 h2)).2).1⟩

end w390667

section w071647
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w977994 : ad L ℚ_[l] d.x * d.e = d.e * ad L ℚ_[l] (d.e *ᵥ d.x) := by
  have h1 := d.ty.1.mem.2.2.2.1
  rw [w581521.L.w550753, sub_mul, sub_eq_zero] at h1
  rw [h1]
  exact (d.ty.1.w319400.2.2 (d.e *ᵥ d.x) (by rw [mulVec_mulVec, d.ty.1.w319400.1])).1

theorem w676917 {z : w295602 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) :
    ad L ℚ_[l] (ad L ℚ_[l] d.x *ᵥ z) * d.e = 0 := by
  rw [w581521.L.w343292, sub_mul, mul_assoc, hz, mul_assoc, w977994 d, ← mul_assoc (ad L ℚ_[l] z), hz]; simp

theorem w548808 {z : w295602 n ℚ_[l]} (hz : ad L ℚ_[l] z * d.e = 0) : ad L ℚ_[l] (d.e *ᵥ d.x) *ᵥ z = 0 := by
  rw [w581521.L.w605519, mulVec_mulVec, hz, zero_mulVec, neg_zero]

theorem w081777 {p : w427199 n ℚ_[l]} (hp : p ∈ Algebra.adjoin ℚ {ad L ℚ_[l] d.x}) :
    ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (p *ᵥ z) * d.e = 0 := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact fun z hz => w676917 d hz
  | algebraMap r =>
    intro z hz
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, w581521.L.w945512, LinearMap.map_smul_of_tower,
      ← w581521.L.w945512, smul_mul_assoc, hz, smul_zero]
  | add x y _ _ hx hy =>
    intro z hz; rw [add_mulVec, w581521.L.w512220, add_mul, hx z hz, hy z hz, add_zero]
  | mul x y _ _ hx hy =>
    intro z hz; rw [← mulVec_mulVec]; exact hx _ (hy z hz)

theorem w444823 {w661683 C : ℕ} (hg : w485211 L l β w661683 c) {k : w872068 n l} (hk : k ∈ d.P C) (y : w295602 n ℚ_[l])
    (hy : ad L ℚ_[l] y * d.e = 0) (hb : v080436 (w972854 l) 1 ((k * t)⁻¹.1 *ᵥ y)) :
    v080436 (w972854 l) ((l : ℝ) ^ β) (d.t₀⁻¹.1 *ᵥ y) := by
  obtain ⟨w370123, w919747, -, w586812⟩ := w185096 d hk
  obtain ⟨w009056, w578897, -⟩ := w814451 w370123
  obtain ⟨⟨w119781, w503587⟩, -, -⟩ := w852756 w009056
  have hce := w343766 w919747
  have w759457 : d.e * k.1 = k.1 * d.e := hce.1 _ (by simp)
  have w958288 : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hx1 : k.1 *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := (w370204 w586812).1
  have w806963 : ∀ z, ad L ℚ_[l] z * d.e = 0 → ad L ℚ_[l] (k.1 *ᵥ z) * d.e = 0 := fun z hz => by
    rw [w119781.w819044 (Units.mul_inv k) z, mul_assoc, ← w958288, ← mul_assoc, mul_assoc k.1, hz]; simp
  have w969324 : ad L ℚ_[l] (k⁻¹.1 *ᵥ y) * d.e = 0 := by
    rw [w503587.w819044 (Units.inv_mul k) y, mul_assoc, ← w759457, ← mul_assoc, mul_assoc k⁻¹.1, hy]; simp
  have w368782 : ∀ i z, ad L ℚ_[l] z * d.e = 0 → z ∈ wt L d.x i → k.1 *ᵥ z ∈ wt L d.x i := fun i z hz hzi => by
    rw [w250258] at *
    have hsplit : ad L ℚ_[l] d.x = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) + ad L ℚ_[l] (d.e *ᵥ d.x) := by
      rw [← w581521.L.w512220, sub_add_cancel]
    have hc1 : k.1 * ad L ℚ_[l] (d.x - d.e *ᵥ d.x) = ad L ℚ_[l] (d.x - d.e *ᵥ d.x) * k.1 := by
      rw [w119781, hx1]
    rw [hsplit, add_mulVec, w548808 d (w806963 z hz), add_zero, mulVec_mulVec, ← hc1, ← mulVec_mulVec,
      w581521.L.w550753, sub_mulVec, w548808 d hz, sub_zero, hzi, mulVec_smul]
  obtain ⟨π, hπ⟩ := w633755 d hg
  have hs := w978442 d π (fun i j y hy => (hπ i).2.2 j y hy)
  have h1 : (1 : w427199 n ℚ_[l]) = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, (1 : ℚ_[l]) • π i :=
    hs (fun _ => 1) (fun j y _ => by rw [one_mulVec, one_smul])
  have w760032 : ∀ i z, π i *ᵥ z ∈ wt L d.x i := fun i z => by
    have : ad L ℚ_[l] d.x * π i = (i : ℚ_[l]) • π i := w566928 d.ty.1.w084346.2.1 fun j _ y hy => by
      rw [← mulVec_mulVec, smul_mulVec]
      by_cases hji : j = i
      · subst hji; rw [(hπ j).2.2 j y hy |>.1 rfl]; exact (w250258.1 hy)
      · rw [((hπ i).2.2 j y hy).2 hji, mulVec_zero, smul_zero]
    rw [w250258, mulVec_mulVec, this, smul_mulVec]
  have hcomm : ∀ z, ad L ℚ_[l] z * d.e = 0 → d.t₀⁻¹.1 *ᵥ (k.1 *ᵥ z) = k.1 *ᵥ (d.t₀⁻¹.1 *ᵥ z) := fun z hz => by
    have hz' : z = ∑ i ∈ Finset.Icc (-2 : ℤ) 2, π i *ᵥ z := by
      conv_lhs => rw [← one_mulVec z, h1]
      rw [Matrix.sum_mulVec]; simp only [one_smul]
    rw [hz', Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [w212911 d (w368782 i _ (w081777 d (hπ i).1 z hz) (w760032 i z)), w212911 d (w760032 i z), mulVec_smul]
  have hm := d.w236842.2.2.2.1
  have heq : d.t₀⁻¹.1 *ᵥ (k⁻¹.1 *ᵥ y) = (d.t₀⁻¹ * t).1 *ᵥ ((k * t)⁻¹.1 *ᵥ y) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul]
    congr 2; group
  have hy' : y = k.1 *ᵥ (k⁻¹.1 *ᵥ y) := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  rw [hy', hcomm _ w969324, heq]
  have := w578897.v821038 (hm.v821038 hb (by positivity) zero_le_one) zero_le_one (by positivity)
  simpa using this

end w071647

section w433149
variable {n : ℕ} {L : w148367 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : w872068 n l}
  (d : w449706 L l c a β B δ w t)

theorem w421074 {r : ℝ} {A B' : w427199 n ℚ_[l]} (ha : w779333 (w972854 l) r A) (hb : w779333 (w972854 l) r B') : w779333 (w972854 l) r (A - B') :=
  fun i => w092959 (ha i) (hb i)

variable (L) in
def w466617 (h' y : w295602 n ℚ_[l]) (s e : ℝ) : Prop := ∃ z ∈ lo L h' 0, v080436 (w972854 l) s z ∧ v080436 (w972854 l) e (y - z)

theorem w523815 {h' : w295602 n ℚ_[l]} {g : w872068 n l} {r ρ s e : ℝ} {y : w295602 n ℚ_[l]} (hg : g ∈ w646443 L (w972854 l) h' r)
    (hg1 : w779333 (w972854 l) 1 g.1) (hr : |r| ≤ ρ) (hs : 0 ≤ s) (he : ρ * s ≤ e) (h : w466617 L h' y s e) :
    w466617 L h' (g.1 *ᵥ y) s e := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  obtain ⟨z', hz', w893446, w101753⟩ := w419229 hg 0 z hz s hs hzs
  have he0 : 0 ≤ e := le_trans (mul_nonneg ((abs_nonneg r).trans hr) hs) he
  refine ⟨z', hz', w893446, ?_⟩
  have : g.1 *ᵥ y - z' = g.1 *ᵥ (y - z) + (g.1 *ᵥ z - z') := by rw [mulVec_sub]; abel
  rw [this]
  refine v080436.add ?_ (w762555 w101753 ((mul_le_mul_of_nonneg_right hr hs).trans he))
  simpa using hg1.v821038 hyz zero_le_one he0

theorem w978326 {h' : w295602 n ℚ_[l]} {M : w427199 n ℚ_[l]} {b s e : ℝ} {y : w295602 n ℚ_[l]}
    (hM : M * ad L ℚ_[l] h' = ad L ℚ_[l] h' * M) (hMb : w779333 (w972854 l) b M) (hb : 0 ≤ b) (hs : 0 ≤ s) (he : 0 ≤ e)
    (h : w466617 L h' y s e) : w466617 L h' (M *ᵥ y) (b * s) (b * e) := by
  obtain ⟨z, hz, hzs, hyz⟩ := h
  exact ⟨M *ᵥ z, w651769 hM 0 hz, hMb.v821038 hzs hb hs, by rw [← mulVec_sub]; exact hMb.v821038 hyz hb he⟩

theorem w158995 {w661683 C : ℕ} (hg : w485211 L l β w661683 c) {k k' κ : w872068 n l} (hk : k ∈ d.P C) (hk' : k' ∈ d.P C)
    (hκ : κ ∈ d.K') :
    w488775 (w972854 l) (((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * w661683 + 3)) ((k * t) * κ * (k' * t)⁻¹) ∧
    w779333 (w972854 l) (((l : ℝ) ^ β) ^ 3) (((k * t) * κ * (k' * t)⁻¹).1 * (1 - d.e₁)) ∧
    ∀ y ∈ lo L d.h' 0, v080436 (w972854 l) 1 y → ∃ y' ∈ lo L d.h' 0,
      v080436 (w972854 l) (((l : ℝ) ^ β) ^ 3 / (l : ℝ) ^ a) (((k * t) * κ * (k' * t)⁻¹).1 *ᵥ y - y') := by
  set g := (k * t) * κ * (k' * t)⁻¹ with w799495
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := w052588 β
  have w055743 : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  obtain ⟨w370123, -, hkp, -⟩ := w185096 d hk
  obtain ⟨w079382, -, w646054, -⟩ := w185096 d hk'
  obtain ⟨w495827, w493947⟩ := w676588 d hκ
  obtain ⟨w009056, w578897, hki⟩ := w814451 w370123
  obtain ⟨w536161, w176928, w467833⟩ := w814451 w079382
  obtain ⟨w926136, w169478, w227262⟩ := w814451 w495827
  obtain ⟨w449538, w125360⟩ := w036934 d
  obtain ⟨⟨w757326, w989014⟩, htc, w504651⟩ := w852756 w449538
  have w860707 := (w852756 w009056).2
  have w774856 := (w852756 w536161).2
  have w827205 := (w852756 w926136).2
  have ce : ∀ {M : w427199 n ℚ_[l]}, (∀ z ∈ w481399 L ℚ_[l], z * M = M * z) → Commute d.e₁ M := fun h => h _ d.cut.1
  have w705840 : d.e₁ * ad L ℚ_[l] d.x = ad L ℚ_[l] d.x * d.e₁ := d.cut.1 d.x
  have w231065 := w497147 d w705840
  have w206037 : (d.t₀⁻¹ * t).1 = d.t₀⁻¹.1 * t.1 := Units.val_mul _ _
  have w657211 : (d.t₀⁻¹ * t)⁻¹.1 = t⁻¹.1 * d.t₀.1 := by rw [_root_.mul_inv_rev, inv_inv, Units.val_mul]
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have w145145 : Commute d.e₁ (d.t₀⁻¹ * t).1 := by rw [w206037]; exact w231065.2.symm.mul_right (ce htc)
  have w779509 : Commute d.e₁ (d.t₀⁻¹ * t)⁻¹.1 := by rw [w657211]; exact (ce w504651).mul_right w231065.1.symm
  have hm := d.w236842.2.2.2.1
  have hmi := d.w236842.2.2.2.2
  have w522798 := w294913 d hg
  have w802162 : w779333 (w972854 l) (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ w661683 * (l : ℝ) ^ β) t.1 := by
    rw [ht]; exact w522798.1.mul hm (by positivity) w055743
  have w196760 : w779333 (w972854 l) ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ w661683)) t⁻¹.1 := by
    rw [hti]; exact hmi.mul w522798.2 w055743 (by positivity)
  have hg1 : g.1 = k.1 * t.1 * κ.1 * (t⁻¹.1 * k'⁻¹.1) := by rw [w799495]; simp only [_root_.mul_inv_rev, Units.val_mul]
  have w549444 : g⁻¹.1 = k'.1 * t.1 * κ⁻¹.1 * (t⁻¹.1 * k⁻¹.1) := by
    rw [w799495]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have w311857 : ∀ {P Q R S U : w427199 n ℚ_[l]} {X Y : ℝ}, 0 ≤ X → 0 ≤ Y → w779333 (w972854 l) 1 P → w779333 (w972854 l) X Q →
      w779333 (w972854 l) 1 R → w779333 (w972854 l) Y S → w779333 (w972854 l) 1 U → w779333 (w972854 l) (X * Y) (P * Q * R * (S * U)) :=
    fun hX hY hP hQ hR hS hU => by
      simpa using ((hP.mul hQ zero_le_one hX).mul hR (mul_nonneg zero_le_one hX) zero_le_one).mul
        (hS.mul hU hY zero_le_one) (mul_nonneg (mul_nonneg zero_le_one hX) zero_le_one) (mul_nonneg hY zero_le_one)
  have hXY : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ w661683 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ w661683)) ≤ ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * w661683 + 3) := by
    have : ((l : ℝ) ^ a) ^ 2 * ((l : ℝ) ^ β) ^ w661683 * (l : ℝ) ^ β * ((l : ℝ) ^ β * (((l : ℝ) ^ a) ^ 2 *
      ((l : ℝ) ^ β) ^ w661683)) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * w661683 + 2) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  have w131366 : ∀ {M : w427199 n ℚ_[l]}, Commute d.e₁ M → Commute (1 - d.e₁) M := fun h => (Commute.one_left _).sub_left h
  have hY : Commute (1 - d.e₁) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) :=
    w131366 (((w145145.mul_right (ce w827205.1)).mul_right w779509).mul_right (ce w774856.2))
  have h1 : d.t₀⁻¹.1 * (k'⁻¹.1 * (1 - d.e₁)) = k'⁻¹.1 * (1 - d.e₁) := by
    rw [← (w131366 (ce w774856.2)).eq, ← mul_assoc, (w359268 d).2]
  have hE : g.1 * (1 - d.e₁) = k.1 * ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) * (k'⁻¹.1 * (1 - d.e₁)) := by
    calc _ = k.1 * (d.t₀.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁))) := by
          rw [hg1, ht, hti]; simp only [mul_assoc]; rw [h1]
      _ = k.1 * (((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1 * k'⁻¹.1) * (1 - d.e₁)) := by
          rw [← hY.eq, ← mul_assoc d.t₀.1, (w359268 d).1]
      _ = _ := by simp only [mul_assoc]
  have w148147 : w779333 (w972854 l) ((l : ℝ) ^ β) (1 - d.e₁) := w421074 (w456729 w770000 hb1) d.w236842.2.2.1
  have w424883 : w779333 (w972854 l) ((l : ℝ) ^ β * 1 * (l : ℝ) ^ β) ((d.t₀⁻¹ * t).1 * κ.1 * (d.t₀⁻¹ * t)⁻¹.1) :=
    (hm.mul w169478 w055743 zero_le_one).mul hmi (by positivity) w055743
  have w931777 : w779333 (w972854 l) (1 * (l : ℝ) ^ β) (k'⁻¹.1 * (1 - d.e₁)) := w467833.mul w148147 zero_le_one w055743
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hg1]; exact w456729 (w311857 (by positivity) (by positivity) w578897 w802162 w169478 w196760 w467833) hXY
  · rw [w549444]; exact w456729 (w311857 (by positivity) (by positivity) w176928 w802162 w227262 w196760 hki) hXY
  · rw [hE]
    exact w456729 ((w578897.mul w424883 zero_le_one (by positivity)).mul w931777 (by positivity) (by positivity))
      (le_of_eq (by ring))
  · intro y hy hy1
    have w308160 : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    have hr1 : |((l : ℝ) ^ a)⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := le_of_eq (abs_of_pos (inv_pos.2 (pow_pos w308160 _)))
    have w367731 : |((l : ℝ) ^ (a + C * β))⁻¹| ≤ ((l : ℝ) ^ a)⁻¹ := by
      rw [abs_of_pos (inv_pos.2 (pow_pos w308160 _))]; exact inv_anti₀ (pow_pos w308160 _) (pow_le_pow_right₀ w937898 (by omega))
    have hw0 : ∀ u : w295602 n ℚ_[l], d.e₁ *ᵥ u ∈ lo L d.h' 0 := fun u =>
      w103552 le_rfl (by rw [w250258, mulVec_mulVec, w975470 d, zero_mulVec]; simp)
    have w333658 : (1 - d.e₁) *ᵥ y ∈ lo L d.h' 0 := by
      rw [sub_mulVec, one_mulVec]; exact Submodule.sub_mem _ hy (hw0 y)
    have w683945 : v080436 (w972854 l) ((l : ℝ) ^ β * 1) ((1 - d.e₁) *ᵥ y) := w148147.v821038 hy1 w055743 zero_le_one
    have s0 : w466617 L d.h' ((1 - d.e₁) *ᵥ y) ((l : ℝ) ^ β) (((l : ℝ) ^ a)⁻¹ * (l : ℝ) ^ β) :=
      ⟨_, w333658, by simpa using w683945, by rw [sub_self]; exact w511512 (by positivity)⟩
    have w566773 : Commute t.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [w757326, w125360]
    have w266023 : t⁻¹.1 *ᵥ d.h' = d.h' := by
      conv_lhs => rw [← w125360]
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    have w310461 : Commute t⁻¹.1 (ad L ℚ_[l] d.h') := by show _ = _; rw [w989014, w266023]
    have w611366 := w497147 d (M := ad L ℚ_[l] d.h') (w959474 d).symm
    have w652546 : Commute (d.t₀⁻¹ * t).1 (ad L ℚ_[l] d.h') := by rw [w206037]; exact w611366.2.mul_left w566773
    have w681645 : Commute (d.t₀⁻¹ * t)⁻¹.1 (ad L ℚ_[l] d.h') := by rw [w657211]; exact w310461.mul_left w611366.1
    have s1 := w523815 (Subgroup.inv_mem _ w646054) w467833 w367731 w055743 le_rfl s0
    have s2 := w978326 w681645.eq hmi w055743 w055743 (by positivity) s1
    have w624511 := w523815 w493947 w169478 hr1 (by positivity) (le_of_eq (by ring)) s2
    have w886459 := w978326 w652546.eq hm w055743 (by positivity) (by positivity) w624511
    have w407511 := w523815 hkp w578897 w367731 (by positivity) (le_of_eq (by ring)) w886459
    obtain ⟨z, hz, -, hwz⟩ := w407511
    have hw : k.1 *ᵥ ((d.t₀⁻¹ * t).1 *ᵥ (κ.1 *ᵥ ((d.t₀⁻¹ * t)⁻¹.1 *ᵥ (k'⁻¹.1 *ᵥ ((1 - d.e₁) *ᵥ y))))) =
        (g.1 * (1 - d.e₁)) *ᵥ y := by rw [hE]; simp only [mulVec_mulVec, mul_assoc]
    have w217210 : Commute d.e₁ g.1 := by
      rw [hg1]
      exact (((ce w860707.1).mul_right (ce htc)).mul_right (ce w827205.1)).mul_right ((ce w504651).mul_right (ce w774856.2))
    refine ⟨g.1 *ᵥ (d.e₁ *ᵥ y) + z, Submodule.add_mem _ ?_ hz, ?_⟩
    · rw [mulVec_mulVec, ← w217210.eq, ← mulVec_mulVec]; exact hw0 _
    · have : g.1 *ᵥ y - (g.1 *ᵥ (d.e₁ *ᵥ y) + z) = (g.1 * (1 - d.e₁)) *ᵥ y - z := by
        rw [← mulVec_mulVec, sub_mulVec, one_mulVec, mulVec_sub]; abel
      rw [this, ← hw]
      exact w762555 hwz (le_of_eq (by ring))

end w433149

theorem w118211 (hG : w681509) : w792789 := by
  intro c
  obtain ⟨w661683, w868705⟩ := hG c
  refine ⟨0, fun C _ => ⟨2 * w661683 + 3, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hg : w485211 L l β w661683 c := w868705 n L ℚ_[l] (w972854 l) _ d.ok.1
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := w052588 β
  have e1 : (l : ℝ) ^ (4 * a + (2 * w661683 + 3) * β) = ((l : ℝ) ^ a) ^ 4 * ((l : ℝ) ^ β) ^ (2 * w661683 + 3) := by
    rw [pow_add, pow_mul', pow_mul']
  have e2 : (l : ℝ) ^ ((2 * w661683 + 3) * β) = ((l : ℝ) ^ β) ^ (2 * w661683 + 3) := by rw [pow_mul']
  intro k hk
  refine ⟨fun k' hk' κ hκ => ?_, fun y hy hb => ?_⟩
  · try intro g
    obtain ⟨h1, h2, h3⟩ := w158995 d hg hk hk' hκ
    refine ⟨by rw [e1]; exact h1, by rw [e2]; exact w456729 h2 (pow_le_pow_right₀ hb1 (by omega)),
      fun y hy hy1 => ?_⟩
    obtain ⟨y', hy', h⟩ := h3 y hy hy1
    refine ⟨y', hy', w762555 h ?_⟩
    rw [e2]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hb1 (by omega)) (by positivity)
  · rw [e2]; exact w762555 (w444823 d hg hk y hy hb) (le_self_pow₀ hb1 (by omega))

end w581521.w608183
