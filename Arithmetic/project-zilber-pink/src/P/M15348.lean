import P.M40914
import P.M11062

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w882884
open Matrix w581521.L w581521.w397618 w581521.v169275.P w581521.w243304 w581521.w243304.Q w581521.w933418.w959494
open w581521.w234091 hiding k
open w933418 (v921748 w940399 Eqv w524132 v159054 v083616)
open LT.A (w369817 w442634 w532108)
variable {D : w063846} {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} {δ : w427199 D.n ℚ}

theorem w013764 {a : ℂ} (h : IsAlgebraic ℚ a) : w119390 fun p v => a ∈ v.V ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    v.V.valuation (a ^ p - a) < 1 → σ a = a := by
  obtain ⟨P, P0, e⟩ := id h
  refine w423463 (w675419 (w288929 h) (w376479 fun b : P.rootSet ℂ => w288929 (IsAlgebraic.sub
    ⟨P, P0, Polynomial.aeval_eq_zero_of_mem_rootSet b.2⟩ h).inv)) fun p v hp ⟨r, k⟩ => ⟨r, fun σ s l => ?_⟩
  have := Fact.mk hp
  have := w620971 hp v.lt
  obtain ⟨n, q⟩ := (mem_bot_iff_intCast p (IsLocalRing.ResidueField v.V)).1 ((Subfield.mem_bot_iff_pow_eq_self _ p).2
    (show IsLocalRing.residue v.V ⟨a, r⟩ ^ p = _ from sub_eq_zero.1 (by rw [← map_pow, ← map_sub]; exact (w768150 _).2 l)))
  have q : v.V.valuation (a - n) < 1 := (w768150 ((⟨a, r⟩ : v.V) - (n : v.V))).1 (by rw [map_sub, map_intCast, q, sub_self])
  have q' : v.V.valuation (σ (a - n)) < 1 := v599491.2 ((v599491.1 q).imp (fun z => by rw [z, map_zero]) fun z t =>
    z ((s _ (h.sub (isAlgebraic_int n)).inv).1 (map_inv₀ σ _ ▸ t)))
  have := v.V.valuation.map_sub_lt q' q
  rw [map_sub σ, map_intCast, sub_sub_sub_cancel_right] at this
  exact sub_eq_zero.1 ((v599491.1 this).resolve_right fun z => z (k ⟨σ a, (Polynomial.mem_rootSet_of_ne P0).2
    ((Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom a P).trans (by rw [e, map_zero]))⟩))
theorem w547644 (K : w559729) [FiniteDimensional ℚ K] : v783488 fun _ v => ∀ σ : ℂ ≃+* ℂ, (∀ x, IsAlgebraic ℚ x → (σ x ∈ v.V ↔ x ∈ v.V)) →
    ∀ a ∈ K, σ a = a := w157990 (w531484 (w373280 K) (w575378 (w376479 fun i => w013764
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (Module.finBasis ℚ K i)).algHom K.val)))) fun _ _ _ ⟨s, h⟩ σ k a r =>
  LinearMap.congr_fun ((Module.finBasis ℚ K).ext (f₁ := (σ.toRingHom.toRatAlgHom.comp K.val).toLinearMap) (f₂ := K.val.toLinearMap)
    fun i => (h i).2 σ k (s _ (Module.finBasis ℚ K i).2 (h i).1)) ⟨a, r⟩
theorem v930599 (b : w524132 D c 𝔱) {A A' : w427199 D.n ℚ} (h : ∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A)
    (h' : ∀ a ∈ 𝔱, A' *ᵥ a = 0 ∧ A' * ad D.L ℚ a = ad D.L ℚ a * A') : A * A' = A' * A := by
  obtain ⟨I, _, β, χ, e, s⟩ := w830886.w821038 b.1 b.2.1
  have k : ∀ A : w427199 D.n ℚ, (∀ a ∈ 𝔱, A *ᵥ a = 0 ∧ A * ad D.L ℚ a = ad D.L ℚ a * A) → ∀ j, ∃ r : ℂ, r • β j = v083616 A *ᵥ β j := fun A h j =>
    (s j).elim (fun z => ⟨0, (zero_smul _ _).trans (.symm ((w121806 (V := LinearMap.ker (v083616 A).mulVecLin)).2 (fun u d => funext fun i =>
      (RingHom.map_mulVec (Rat.castHom ℂ) A u i).symm.trans (by simp [(h u d).1])) z))⟩) fun z => Submodule.mem_span_singleton.1
    (LT.v049065 β fun l d => by_contra fun q => (z l fun o => q (o ▸ Submodule.mem_span_singleton_self _)).elim fun t g =>
      g (w830886.w210605 β (e t) (by
        rw [← mulVec_smul, ← e, w532108, w532108, mulVec_mulVec, mulVec_mulVec]
        exact congrArg (· *ᵥ β j) ((w121806 (V := LinearMap.eqLocus (LinearMap.mulRight ℂ (v083616 A) ∘ₗ w447472 D.L ℂ)
          (LinearMap.mulLeft ℂ (v083616 A) ∘ₗ w447472 D.L ℂ))).2 (fun u d => show ad D.L ℂ _ * v083616 A = v083616 A * ad D.L ℂ _ by
            rw [show ad D.L ℂ (LT.A.v083616 u) = v083616 (ad D.L ℚ u) from (w895498 D.L (Rat.castHom ℂ) u).symm, ← w728465, ← w728465, (h u d).2]) t.2)) d).symm)
  refine Matrix.map_injective (Rat.cast_injective (α := ℂ)) (toLin'.injective (β.ext fun j => ?_))
  obtain ⟨r, q⟩ := k A h j
  obtain ⟨r', q'⟩ := k A' h' j
  simp only [toLin'_apply, w728465, ← mulVec_mulVec, ← q, ← q', mulVec_smul, smul_comm r r']
theorem w665273 (w482155 : w700457) (b : w524132 D c 𝔱) {C : D.v410370} {σ u} (n : C.w180751 σ c c u) (h : D.Hom D δ) (k : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    v080706 u * w693447 δ = w693447 δ * v080706 u := by
  obtain ⟨u', w, -⟩ := (v674970 D (w964141 C) σ _ _ u n).1
  have f : ∀ a ∈ 𝔱, v080706 u *ᵥ w342685 a = w342685 a := fun a r => (w880908 w.c).1 (by
    obtain ⟨d, A, -, p, e, -⟩ := w404253 a a
    refine ⟨d, A, A, p, e, e, fun N l i => w482155 D C σ c u n A (w369817 ((w442634 _ _).trans ((w830886.w261691 b.2.1 (w581521.LT.A.w021289.2 b.1.2.2)
      (w783293.2 (e ▸ 𝔱.smul_mem _ r))).trans (funext fun _ => rfl)))) N i l⟩)
  have w702372 : ∀ (φ : w691908 →ₗ[ℚ] ℚ) (x : w691908) (q : ℚ), φ (x * algebraMap ℚ w691908 q) = φ x * q := fun φ x q => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have l : ∀ (φ : w691908 →ₗ[ℚ] ℚ) (g : w427199 D.n w691908) (A : w427199 D.n ℚ), (g * w693447 A).map φ = g.map φ * A ∧ (w693447 A * g).map φ = A * g.map φ :=
    fun φ g A => ⟨Matrix.ext fun i j => by simp [mul_apply, w693447, w702372],
      Matrix.ext fun i j => by simp [mul_apply, w693447, ← Algebra.smul_def]⟩
  suffices (v080706 u - 1) * w693447 (δ - 1) = w693447 (δ - 1) * (v080706 u - 1) by
    rw [map_sub, w035830] at this
    exact sub_eq_zero.1 (.trans (by noncomm_ring) (sub_eq_zero.2 this))
  refine Matrix.ext fun i j => sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => (map_sub φ _ _).trans (sub_eq_zero.2
    (congrFun₂ ((l φ _ _).1.trans ((v930599 b (fun a r => ⟨funext fun i => ?_, ?_⟩) fun a r => ⟨?_, ?_⟩).trans (l φ _ _).2.symm)) i j)))
  · have := congrArg φ (congrFun (show (v080706 u - 1) *ᵥ w342685 a = 0 by rw [sub_mulVec, f a r, one_mulVec, sub_self]) i)
    simpa [mulVec, dotProduct, w342685, w702372, -Matrix.sub_apply] using this
  · rw [← (l φ _ _).1, ← (l φ _ _).2, sub_mul, mul_sub, ← w418018, w.h, f a r, one_mul, mul_one]
  · rw [sub_mulVec, k a r, one_mulVec, sub_self]
  · rw [sub_mul, mul_sub, h.1, k a r, one_mul, mul_one]
theorem w457624 : w352068 := by
  intro _ _ fn w482155 cn _ w249014 w072722 _ D C c 𝔱 w641148
  obtain ⟨K, _, fx⟩ := w249014 D C c 3 (w072722 D c 𝔱 w641148).1 three_pos dvd_rfl
  refine w157990 (w531484 (cn D c 𝔱 3 w641148 three_pos dvd_rfl) (w547644 K)) ?_
  rintro p v hp ⟨cn, w331580⟩ δ ty _ ⟨γ, a, γ', a', rfl⟩
  have h := (cn δ ty).1
  have b := (w083399 (w083399 h a).2 a').1
  refine ⟨(pow_one p).symm ▸ b.1, b.2.1, fun σ β y y' y'' u u'' s n n'' li => ?_⟩
  obtain ⟨u₀, n₀⟩ := (fx σ (w331580 σ s)).2.1
  obtain ⟨u₁, w, n₁, -⟩ := (v674970 D (w964141 C) σ _ _ u₀ n₀).1
  obtain ⟨u', w', -⟩ := (v674970 D (w964141 C) σ _ _ u n).1
  have m₁ := w840864 n a
  have m₂ := w840864 n'' (inv_mem a')
  rw [← w149260, ← w354353, ← mul_assoc, (w745033 γ').1, one_mul, w354353, w149260, inv_inv] at m₂
  obtain ⟨y₂, t, n₂, e⟩ := (w964141 C).tot _ σ _ _ u₀ (Nat.mul_pos three_pos (pow_pos hp.pos 2)) (Dvd.intro _ rfl) n₀ _ (C.wf _ _ _ _ m₁).1
  obtain ⟨r, n₃, l, -⟩ := w581521.w701186.v481252 fn h.1 h.1 three_pos dvd_rfl w.c w.symm.c w.i (w665273 w482155 w641148 n₀ h.1.2.1 ty.2.1) n₂ m₂ e
    (by simpa using w587449 (C.wf _ _ _ _ m₂).2.2.1 (C.wf _ _ _ _ n₁).2.2.1)
  obtain ⟨γ₁, g₁, -, e₁⟩ := w355095 m₁ n₂
  obtain ⟨γ₂, g₂, -, e₂⟩ := w355095 n₃ m₂
  replace e₁ := w254000 e₁
  replace e₂ := w254000 e₂
  rw [w394899 (w555095 n₂) (w555095 n₃)] at l
  rw [w394899 (w555095 n) (w555095 n'')] at li
  simp only [w001372, w302944] at e₁ e₂
  refine ⟨γ₁, g₁, γ₂, g₂, w230366 ?_⟩
  rw [← mul_one (w693447 β), ← w'.i, ← mul_assoc, ← li, w700150, w700150, w700150, w700150, ← mul_assoc (v080706 u''), e₂, mul_assoc, mul_assoc,
    mul_assoc, ← mul_assoc (v080706 r), l, e₁, mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (w693447 (w277309 γ⁻¹.1)), ← w700150, (w745033 γ).1, w035830,
    one_mul, w'.i, mul_one]

end w581521.w882884
