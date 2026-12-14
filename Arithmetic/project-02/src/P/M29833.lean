import P.M40265

namespace w439130.w902588.v581810

open IntermediateField
open scoped Classical NNReal

noncomputable def w179797.conj {Ω : Type} [Field Ω] (γ : Ω ≃+* Ω) (d : Derivation ℤ Ω Ω) : Derivation ℤ Ω Ω :=
  Derivation.mk' (AddMonoidHom.toIntLinearMap
    { toFun := fun c => γ.symm (d (γ c)), map_zero' := by simp, map_add' := by simp }) fun a b => by simp

theorem w804461 : w897268 := by
  intro ad nm pa ld w492569 ib L Ω F _ _ _ _ _ _ t ht hg C b d a ha hd q hq
  rcases hd with hd | ⟨hG, hL, hN⟩
  · obtain ⟨S, M, hM, -⟩ := (nm L Ω F t ht hg C).1 b
    exact (w492569 L Ω F t ht hg C.X b S M hM d a hd ha q hq).1
  obtain ⟨r, e, he, hon, hinv⟩ := ib L Ω F t ht hg C b hG
  obtain ⟨S, M, hM, hS, -⟩ := hG
  obtain ⟨lift, θ, hθ, -, -, move⟩ := pa Ω F C.X
  obtain ⟨u0, ⟨w, w502155, hw⟩, w739387⟩ := (ad.mean L Ω t ht).w405995 C.N b
  have w579066 : w ≠ 0 := fun h => by simp [← hw, h, w553964] at u0
  have w379196 : b.1 w ≠ 0 := by simpa using w579066
  have w247127 : b.1 w < 1 := (w607921 w379196).1 (hw ▸ u0)
  have log : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (algebraMap L Ω c) = 0) → b.1 (δ w) ≤ b.1 w → w980634 b.1 δ :=
    fun δ h h' => (ld L Ω t ht b δ w (fun c => ⟨0, by simp [h]⟩) w579066 w247127 h').1
  have zero : ∀ δ : Derivation ℤ Ω Ω, (∀ c, δ (algebraMap L Ω c) = 0) → δ w = 0 → ∀ c, δ c = 0 := by
    intro δ h h' c
    by_contra hc
    have c0 : 0 < b.1 c := pos_iff_ne_zero.2 (by simpa using fun e : c = 0 => hc (by simp [e]))
    have := log ((c / w / δ c) • δ) (by simp [h]) (by simp [h']) c
    rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hc, map_div₀,
      div_le_iff₀ (pos_iff_ne_zero.2 w379196)] at this
    exact absurd (mul_lt_of_lt_one_right c0 w247127) (not_lt.2 this)
  have em : ∀ i, e i ∈ C.X.R 2 0 := fun i => he ▸ Submodule.subset_span ⟨i, rfl⟩
  have key : ∀ i, b.1 (θ d ⟨e i, em i⟩) ≤ 1 := by
    intro i
    by_cases h0 : d w = 0
    · rw [show d = 0 from Derivation.ext (zero d hL h0)]
      simp
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = (w / d w) • d := ⟨_, rfl⟩
    have w811247 : ∀ c, δ (algebraMap L Ω c) = 0 := by simp [hδ, hL]
    have w121154 : δ w = w := by simp [hδ, h0]
    obtain ⟨a', ⟨ha', -⟩, -⟩ := lift δ 0
    have lt := (w492569 L Ω F t ht hg C.X b S M hM δ a' (log δ w811247 (by rw [w121154])) ha' _ (em i)).2
      (fun c => by simp [w811247]) hS ((w927731 hon).1 i).le
    rw [hθ δ a' ha' ⟨e i, em i⟩] at lt
    have mem : θ δ ⟨e i, em i⟩ ∈ C.N.1 := by
      have := ht.char
      have := ht.closed
      have := ht.alg
      have : CharZero C.N.1 := charZero_of_injective_algebraMap (algebraMap L C.N.1).injective
      have : Algebra.IsAlgebraic C.N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) _
      have : IsAlgClosure C.N.1 Ω := ⟨inferInstance, inferInstance⟩
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C.N.1) (θ δ ⟨e i, em i⟩)).2 fun γ => by
        refine (move (C.ρ γ) γ.toRingEquiv (C.w144029 γ) δ δ (fun c => ?_) _ _ (by simp [hinv, C.fix, C.X.hD])).symm
        have w923192 : γ w = w := γ.commutes ⟨w, w502155⟩
        have w691452 : ∀ c, γ (algebraMap L Ω c) = algebraMap L Ω c := fun c => γ.commutes (algebraMap L C.N.1 c)
        have := zero (w179797.conj γ.toRingEquiv δ - δ) (fun c => by simp [w179797.conj, w691452, w811247])
          (by simpa [w179797.conj, w923192, w121154, sub_eq_zero] using γ.symm_apply_eq.2 w923192.symm) c
        exact γ.symm_apply_eq.1 (by simpa [w179797.conj, sub_eq_zero] using this)
      exact hy ▸ y.2
    have le : b.1 (θ δ ⟨e i, em i⟩) ≤ b.1 w := by
      by_cases z : b.1 (θ δ ⟨e i, em i⟩) = 0
      · simp [z]
      obtain ⟨m, hm⟩ := w739387 _ mem
      have m0 : (0 : ℝ) < m := (mul_pos_iff_of_pos_right u0).1 (hm ▸ (w607921 z).2 lt)
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) < m by exact_mod_cast m0)
      rw [← w240364 w379196 z, hm, hw]
      nlinarith
    rw [hδ, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_div₀, div_mul_eq_mul_div,
      div_le_iff₀ (pos_iff_ne_zero.2 (by simpa using h0))] at le
    exact (le_of_mul_le_mul_left le (pos_iff_ne_zero.2 w379196)).trans (hN w w502155 w247127.le)
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he.ge hq)
  rw [hθ d a ha ⟨_, hq⟩, show (⟨_, hq⟩ : C.X.R 2 0) = ∑ i, c i • ⟨e i, em i⟩ from Subtype.ext (by simp), map_sum]
  refine b.1.map_sum_le fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_right' (key i)).trans ((w927731 hon).2 c i)

end w439130.w902588.v581810
