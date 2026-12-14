import P.M25505
import P.M79028
import P.M57893
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.w355979.w630910
open Matrix Finset w581521.L Module
open scoped ComplexOrder

variable {n : ℕ} {L : w148367 n}
theorem v512875 (z u : w295602 n ℂ) : star (ad L ℂ z *ᵥ u) = ad L ℂ (star z) *ᵥ star u := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w503331 (y : w295602 n ℝ) : star (v337716 y) = v337716 y := funext fun i => Complex.conj_ofReal (y i)
theorem w456816 (y : w295602 n ℂ) (w : w295602 n ℂ) : w178655 L y *ᵥ w = w + (2 : ℂ) • ad L ℂ y *ᵥ ad L ℂ y *ᵥ w := by
  rw [w178655, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem w376539 (y : w295602 n ℝ) (w : w295602 n ℂ) : star (w178655 L (v337716 y) *ᵥ w) = w178655 L (v337716 y) *ᵥ star w := by
  rw [w456816, w456816, star_add, star_smul, v512875, v512875, w503331, star_ofNat]
variable (L) in
def w931005 : w295602 n ℂ →ₗ[ℂ] End ℂ (w295602 n ℂ) := toLin'.toLinearMap ∘ₗ w447472 L ℂ
theorem w059037 (x v : w295602 n ℂ) : w931005 L x v = ad L ℂ x *ᵥ v := rfl
theorem w121806 {U : w508236 n} {W : Submodule ℂ (w295602 n ℂ)} (h : ∀ x ∈ U, v337716 (w729349 x) ∈ W) : v015092 U ≤ W :=
  Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem w481399 {D : w063846} {U : w508236 D.n} {c : w295602 D.n ℂ} : w189078 (w931005 D.L) (v015092 U) c ↔ c ∈ v015092 (D.w481399 U) := by
  refine ⟨fun h => w101330.2 fun φ => w860166.2 fun x a => funext fun i => ?_, fun h => w121806 (W := LinearMap.ker ((w931005 D.L).flip c))
    fun x a => w121806 (W := LinearMap.ker (w931005 D.L (v337716 (w729349 x)))) (fun z b => ?_) h⟩
  · have := congrArg φ (congrFun (h _ (Submodule.subset_span ⟨x, a, rfl⟩)) i)
    rw [w059037, w108612, w691207] at this
    simpa [w343542, mulVec, dotProduct, ← Rat.smul_def] using this
  · rw [LinearMap.mem_ker, w059037, w108612, ← w801708, w412362, w860166.1 b x a]
    exact funext fun _ => by simp [v337716, w729349]

theorem v233583 (o : w453838) {𝔥 : Set (w427199 n ℂ)} {U : w508236 n} {V : Submodule ℂ (w295602 n ℂ)} (i : ∀ x ∈ 𝔥, ∃ a ∈ V, x = ad L ℂ a)
    (H : ∀ T P, w420888 L T P → (∀ x ∈ 𝔥, w560912 P x) → v010796 P U) (h : w295602 n ℂ) (w504903 : ⨆ t : ℝ, End.eigenspace (w931005 L h) t = ⊤)
    (v : V ≤ w856897 (w931005 L h)) : ∀ a ∈ v015092 U, a ∈ w856897 (w931005 L h) ∧ (a ∈ w856897 (w931005 L (-h)) → w931005 L h a = 0) := by
  obtain ⟨T, P, t, g, m, t0, e⟩ := o n L (ad L ℂ h) (fun x => (w343292 h x).symm) w504903
  have w942729 : ∀ a, ∑ k ∈ T, P k *ᵥ a = a := fun a => by rw [← sum_mulVec, g.sum, one_mulVec]
  have ev : ∀ k a, ad L ℂ h *ᵥ P k *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by rw [mulVec_mulVec, e, smul_mulVec]
  have w728383 : ∀ k a, P k *ᵥ ad L ℂ h *ᵥ a = (t k : ℂ) • P k *ᵥ a := fun k a => by
    rw [← w942729 a, mulVec_sum, mulVec_sum, mulVec_sum, smul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [ev, mulVec_smul]
    by_cases q : k = l
    · rw [q]
    · rw [mulVec_mulVec, g.w358304 k l q, zero_mulVec, smul_zero, smul_zero]
  have kl : ∀ k (s : ℝ) a, ad L ℂ h *ᵥ a = (s : ℂ) • a → (k ∈ T → t k ≠ s) → P k *ᵥ a = 0 := fun k s a q z => by
    by_cases c : k ∈ T
    · have := w728383 k a
      rw [q, mulVec_smul, ← sub_eq_zero, ← sub_smul] at this
      exact (smul_eq_zero.1 this).resolve_left fun w => z c (Complex.ofReal_injective (sub_eq_zero.1 w)).symm
    · rw [g.off k c, zero_mulVec]
  have w571971 : ∀ k < 0, w856897 (w931005 L h) ≤ LinearMap.ker (P k).mulVecLin := fun k w450000 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k s a q fun c => ((m (Or.inr c) (Or.inl rfl) w450000).trans_le (t0.trans_le s0)).ne
  have w603763 : ∀ k > 0, w856897 (w931005 L (-h)) ≤ LinearMap.ker (P k).mulVecLin := fun k w450000 => Submodule.span_le.2 fun a ⟨s, s0, q⟩ =>
    kl k (-s) a (by rw [Complex.ofReal_neg, neg_smul, ← q, w059037, w846479, neg_mulVec, neg_neg])
      fun c => (((neg_nonpos.2 s0).trans t0.ge).trans_lt (m (Or.inl rfl) (Or.inr c) w450000)).ne'
  have w613781 := H T P g fun x hx k l kl => by
    obtain ⟨a, b, rfl⟩ := i x hx
    rw [← w942729 a, w963047, mul_sum, sum_mul]
    refine sum_eq_zero fun j _ => ?_
    by_cases q : l = j + k
    · rw [show P j *ᵥ a = 0 from w571971 j (by omega) (v b), w611040, mul_zero, zero_mul]
    · exact g.w059037 j k l a q
  intro a ha
  have z : ∀ k < 0, P k *ᵥ a = 0 := fun k w450000 => w121806 (W := LinearMap.ker (P k).mulVecLin) (fun x b =>
    (congrArg (P k *ᵥ ·) (funext fun i => Complex.ofReal_ratCast (x i))).trans (w613781 x b k w450000)) ha
  refine ⟨w942729 a ▸ Submodule.sum_mem _ fun k c => ?_, fun w => ?_⟩
  · rcases lt_or_ge k 0 with q | q
    · rw [z k q]; exact zero_mem _
    · exact Submodule.subset_span ⟨t k, t0.ge.trans (m.monotoneOn (Or.inl rfl) (Or.inr c) q), ev k a⟩
  · rw [w059037, ← w942729 a, mulVec_sum]
    refine sum_eq_zero fun k _ => ?_
    rcases lt_trichotomy k 0 with q | rfl | q
    · rw [z k q, mulVec_zero]
    · rw [ev, t0, Complex.ofReal_zero, zero_smul]
    · rw [show P k *ᵥ a = 0 from w603763 k q w, mulVec_zero]

theorem w911397 : w587707 := fun o D y hy 𝔥 h1 h2 => by
  have h := w915505 hy
  have i : ∀ x ∈ 𝔥, ∃ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, x = ad D.L ℂ a := fun x m => by
    obtain ⟨a, rfl⟩ := w492796 h fun a => ((h1 x m).1 a).symm
    exact ⟨a, Submodule.subset_span m, rfl⟩
  have sp : ∀ (W : Submodule ℂ (w295602 D.n ℂ)) w, (∀ x ∈ 𝔥, x *ᵥ w ∈ W) → ∀ a ∈ Submodule.span ℂ {a | ad D.L ℂ a ∈ 𝔥}, w931005 D.L a w ∈ W :=
    fun W w k => Submodule.span_le (p := W.comap ((w931005 D.L).flip w)) |>.2 fun a m => k _ m
  obtain ⟨Q, q, e⟩ : ∃ Q : w427199 D.n ℂ, Q.PosDef ∧ Q = -(w825663 D.L ℂ * w178655 D.L (v337716 y)) := ⟨_, w444814 h.2, by
    rw [w178655, w325980, w108612]
    ext a b
    simp [sq, Matrix.mul_apply, Matrix.one_apply, apply_ite]⟩
  have ay : ∀ a ∈ v015092 (D.v804134 y), ad D.L ℂ (v337716 y) *ᵥ a ∈ v015092 (D.v804134 y) :=
    w121806 (W := (v015092 (D.v804134 y)).comap (w931005 D.L (v337716 y))) fun x b => by
      rw [Submodule.mem_comap, w059037, w108612, ← w801708]
      exact w101330.2 fun φ => w990276.1 ((w115923 (w958473 hy)).2.2 x b) (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)
  obtain ⟨σ, hσ⟩ : ∃ σ : w295602 D.n ℂ →ₛₗ[starRingEnd ℂ] w295602 D.n ℂ, ∀ a, σ a = -(w178655 D.L (v337716 y) *ᵥ star a) :=
    ⟨⟨⟨fun a => -(w178655 D.L (v337716 y) *ᵥ star a), fun a b => by rw [star_add, mulVec_add, neg_add]⟩, fun c a => by
      simp only [star_smul, mulVec_smul, smul_neg, starRingEnd_apply]⟩, fun _ => rfl⟩
  obtain ⟨A, B⟩ := w581393 (σ := σ)
    { inner := fun u v => star u ⬝ᵥ Q *ᵥ v
      conj_inner_symm := fun u v => by
        rw [star_dotProduct v, starRingEnd_apply, star_star, star_mulVec, q.1.eq, ← dotProduct_mulVec]
      re_inner_nonneg := fun u => q.posSemidef.re_dotProduct_nonneg u
      add_left := fun u v w => by rw [star_add, add_dotProduct]
      smul_left := fun u v c => by rw [star_smul, smul_dotProduct]; rfl
      definite := fun u z => by_contra fun k => (q.dotProduct_mulVec_pos k).ne' z }
    ⟨w605519, fun a b => LinearMap.ext fun v => by
      simp only [w059037, w343292, LinearMap.sub_apply, End.mul_apply, sub_mulVec, mulVec_mulVec], toLin'.injective.comp (w304938 h), fun d k => by
        obtain ⟨δ, rfl⟩ := toLin'.surjective d
        obtain ⟨a, rfl⟩ := w492796 (δ := δ) h fun x => toLin'.injective (by rw [map_sub, toLin'_mul, toLin'_mul]; exact k x)
        exact ⟨a, rfl⟩, fun a m c k => sp ⊥ c (fun x b => (h1 x b).2 c (w481399.1 k)) a m, v233583 o i h2⟩
    (fun a u v => by
      show star (ad D.L ℂ (σ a) *ᵥ u) ⬝ᵥ Q *ᵥ v = star u ⬝ᵥ Q *ᵥ ad D.L ℂ a *ᵥ v
      rw [v512875, hσ, star_neg, w376539, star_star, e, w846479, neg_mulVec, neg_mulVec, neg_mulVec, neg_dotProduct_neg, ← mulVec_mulVec,
        ← mulVec_mulVec, w519622, (w582246 (w178239 h)).w059037, dotProduct_neg])
    (w121806 (W := (v015092 (D.v804134 y)).comap σ) fun x b => by
      have m : v337716 (w729349 x) ∈ v015092 (D.v804134 y) := Submodule.subset_span ⟨x, b, rfl⟩
      rw [Submodule.mem_comap, hσ, w503331, w456816]
      exact neg_mem (add_mem m (Submodule.smul_mem _ _ (ay _ (ay _ m)))))
  refine ⟨fun a k => w481399.1 (A a (sp ⊥ a k)), fun W k => (B W fun a m w b => sp W w (fun x c => k x c w b) a m).imp fun W' c =>
    ⟨c.1, fun x m w b => ?_⟩⟩
  obtain ⟨a, d, rfl⟩ := i x m
  exact c.2 a d w b

end w581521.w355979.w630910
