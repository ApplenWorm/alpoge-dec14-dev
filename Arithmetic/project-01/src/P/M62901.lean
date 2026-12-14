module
public import P.M38405

noncomputable section
namespace w439130.w611278.Dual
open Filter

namespace w904649

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem w555774 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • w443008 τ q = w443008 τ fun j => c * q j := by
  simp only [w443008, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem w543931 (q : Fin g ⊕ Fin g → ℚ) : w443008 τ (fun j => -q j) = -w443008 τ q := by
  simp only [w443008, ← Matrix.mulVec_neg]
  congr 1
  funext j
  simp

theorem w312546 {M : ℕ} {p : Fin g → ℂ} (h : w836993 τ M p) : w836993 τ M (-p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨-n, ?_⟩
  rw [← w543931]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem w519223 {M : ℕ} {p q : Fin g → ℂ} : w836993 τ M (p - q) ↔ w836993 τ M (q - p) :=
  ⟨fun h => neg_sub p q ▸ w312546 h, fun h => neg_sub q p ▸ w312546 h⟩

theorem w859650 {c : ℕ} (hc : 0 < c) {p : Fin g → ℂ} : w836993 τ c ((c : ℂ) • p) ↔ w836993 τ 1 p := by
  have key : ∀ n : Fin g ⊕ Fin g → ℤ, (c : ℂ) • w443008 τ (fun j => ((1 : ℕ) : ℚ) * n j) = w443008 τ fun j => (c : ℚ) * n j :=
    fun n => by
      have := w555774 (τ := τ) (c : ℚ) fun j => (n j : ℚ)
      simp only [Rat.cast_natCast] at this
      simpa only [Nat.cast_one, one_mul] using this
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, smul_right_injective (Fin g → ℂ) (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0) ?_⟩
    simp only
    rw [hn, key]
  · rintro ⟨n, rfl⟩
    exact ⟨n, key n⟩

end w904649

open w904649 in
public theorem w406621 : w461404 := by
  intro w900837 w228464 w769049 w319278 w497603 w683842
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ J _ Λ G F g' R hR W T Ψ _ _ x' hT hG w123249 w636301 w548828 hx' w384628
  obtain ⟨-, -, w703297, -⟩ := w228464 g M hM τ hEven hAlg
  obtain ⟨w131366, w415612⟩ := w319278 g M hM τ hEven hAlg E x hx
  obtain ⟨w346719, w934185⟩ := w319278 g' R hR W w636301 w548828 Ψ x' hx'
  haveI : Countable E := w131366
  haveI : Countable Ψ := w346719
  have w221876 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let T' : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (R : ℂ) • T.toLinearMap
  have hT' : ∀ z, T' z = (R : ℂ) • T z := fun z => rfl
  have w585917 : ∀ j p, w836993 τ M p → Λ j p := by
    rintro j p ⟨n, hn⟩
    have w646646 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine (hG j p).2 ⟨fun k => M * M * n k, ?_, ?_⟩
    · rw [hn]
      congr 1
      funext k
      push_cast
      field_simp
    · have h0 : (fun k => (((M * M * n k : ℤ)) : ZMod (M ^ 2))) = 0 := by
        funext k
        have : ((M ^ 2 : ℕ) : ZMod (M ^ 2)) = 0 := ZMod.natCast_self _
        rw [Pi.zero_apply]
        push_cast at this ⊢
        rw [← sq, this, zero_mul]
      rw [h0]
      exact zero_mem _
  have w441413 : ∀ z : J → Fin g → ℂ, (∀ j, w836993 τ M (z j)) → w836993 W R (T' z) := fun z hz => by
    rw [hT']
    exact (w859650 hR).2 ((w384628 z).2 fun j => w585917 j _ (hz j))
  let e : (J → Fin g → ℂ) ≃ₜ (Unit → Fin g' → ℂ) :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.smulOfNeZero (R : ℂ) w221876)).trans
      (Homeomorph.funUnique Unit (Fin g' → ℂ)).symm
  have he : ∀ z, e z () = T' z := fun z => rfl
  have hgen : ∀ᶠ z in residual (J → Fin g → ℂ), (∃ ev : J → E →ₐ[w687479] ℂ, (∀ j, w078688 τ x (z j) (ev j)) ∧
      v754733 (E := fun _ => E) ev) ∧ ∃ w521630 : Ψ →ₐ[w687479] ℂ, w078688 W x' (T' z) w521630 := by
    refine (w415612 J).and ?_
    have hW' := w934185 Unit
    rw [← e.residual_map_eq] at hW'
    exact (Filter.eventually_map.1 hW').mono fun z ⟨ev, w573381, _⟩ => ⟨ev (), he z ▸ w573381 ()⟩
  obtain ⟨z, ⟨ev, w573381, hind⟩, w521630, hv'⟩ := (dense_of_mem_residual hgen).nonempty
  have hinj : Function.Injective w521630 := (w521630 : Ψ →+* ℂ).injective
  have key : ∀ σ : ℂ ≃ₐ[w687479] ℂ, (∀ y, σ (w521630 y) = w521630 y) ↔ ∀ j (f : F j), σ (ev j f) = ev j f := by
    intro σ
    choose w hw using fun j => w703297 σ (z j)
    have w443002 : w492574 W R σ (T' z) (T' w) := w769049 g M hM τ hEven hAlg g' R W J T' hR w636301 w548828 w441413 σ z w hw
    obtain ⟨-, w495259, hvp, -⟩ := w497603 g' R hR W w636301 w548828 Ψ x' hx' (T' z) w521630 hv'
    have hq : w078688 W x' (T' w) ((σ : ℂ →ₐ[w687479] ℂ).comp w521630) := (w495259 σ (T' w)).1 w443002
    have h1 : (∀ y, σ (w521630 y) = w521630 y) ↔ w836993 W R (T' w - T' z) := by
      constructor
      · intro h
        have hc : (σ : ℂ →ₐ[w687479] ℂ).comp w521630 = w521630 := AlgHom.ext h
        rw [hc] at hq
        exact w519223.1 ((hvp (T' w)).1 hq)
      · intro h y
        have hq' : w078688 W x' (T' w) w521630 := (hvp (T' w)).2 (w519223.1 h)
        obtain ⟨huniq, -⟩ := w497603 g' R hR W w636301 w548828 Ψ x' hx' (T' w) w521630 hq'
        exact AlgHom.congr_fun (huniq _ hq) y
    have h2 : w836993 W R (T' w - T' z) ↔ ∀ j, Λ j (w j - z j) := by
      rw [← map_sub, hT', w859650 hR, w384628]
      rfl
    refine h1.trans (h2.trans (forall_congr' fun j => ?_))
    refine (w683842 g M hM τ hEven hAlg E x hx Θ (Λ j) (G j) (z j) (ev j) σ (w j) hT (hG j) (w573381 j) (hw j)).symm.trans ?_
    constructor
    · intro h f
      exact h f ((w123249 j f).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (w123249 j y).2 hy
      exact h f
  have w660186 : ∀ j (f : F j), ev j f ∈ w521630.range := fun j f =>
    (w900837 Ψ w521630).1 (ev j f) fun σ hσ => (key σ).1 hσ j f
  let i : ∀ j, F j →ₐ[w687479] Ψ := fun j =>
    (AlgEquiv.ofInjective w521630 hinj).symm.toAlgHom.comp (((ev j).comp (F j).val).codRestrict w521630.range (w660186 j))
  have hi : ∀ j f, w521630 (i j f) = ev j f := fun j f => by
    rw [← AlgEquiv.ofInjective_apply w521630 hinj (i j f)]
    show ((AlgEquiv.ofInjective w521630 hinj) ((AlgEquiv.ofInjective w521630 hinj).symm ⟨ev j f, w660186 j f⟩) : ℂ) = ev j f
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_, ?_⟩
  · intro j n y hy
    have w716559 : LinearIndependent w687479 ((F j).val.toLinearMap ∘ y) :=
      hy.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hE := hind j n _ w716559
    rw [linearIndependent_iff'] at hE ⊢
    intro s c hs k hk
    have hmem : ∀ b ∈ IntermediateField.adjoin w687479 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j')),
        w521630 b ∈ IntermediateField.adjoin w687479 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) := by
      intro b hb
      have hb' : w521630 b ∈ (IntermediateField.adjoin w687479 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).map w521630 :=
        ⟨b, hb, rfl⟩
      rw [IntermediateField.adjoin_map] at hb'
      refine IntermediateField.adjoin.mono _ _ _ ?_ hb'
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
      obtain ⟨j', hj', f, rfl⟩ := ha
      exact ⟨j', hj', f, (hi j' f).symm⟩
    have := hE s (fun k => ⟨w521630 (c k), hmem _ (c k).2⟩) (by
      have h := congrArg w521630 hs
      simp only [map_sum, map_zero, Function.comp_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, hi]
      rfl) k hk
    have h0 := congrArg Subtype.val this
    exact Subtype.ext (hinj (by simpa using h0))
  · refine eq_top_iff.2 fun a _ => ?_
    set Φ := IntermediateField.adjoin w687479 (⋃ j, Set.range (i j))
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (w900837 Φ (w521630.comp Φ.val)).1 (w521630 a) fun σ w221642 => by
      have hfix : ∀ j (f : F j), σ (ev j f) = ev j f := fun j f => by
        have := w221642 ⟨i j f, IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, f, rfl⟩)⟩
        simpa only [AlgHom.comp_apply, IntermediateField.val_mk, hi] using this
      exact (key σ).2 hfix a
    have : (φ : Ψ) = a := hinj hφ
    exact this ▸ φ.2

end w439130.w611278.Dual
