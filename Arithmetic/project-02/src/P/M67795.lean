import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w433511

open Module IntermediateField

theorem bound (hE : v834990) {M : v827334} (Γ : w233111 M) (ψ : M.K) (Z : v383891 Γ ψ)
    (hψ : Transcendental M.F ψ) (m : ℕ) (f : Γ.V) (hf : f.1 ∈ w146028 M.F ψ m) :
    Γ.ρ f ∈ v658004 M.v760515 (fun Q => Γ.ρ (Z.t Q)) m := by
  refine Submodule.subset_span ?_
  intro Q hQ
  obtain ⟨hg, heq⟩ := Z.germ Q hQ
  have h1 := ((hE M Γ Q (Z.A Q) ψ hg hψ).2 _ heq).2.1 m f.1 f.2 hf
  have h2 : Γ.ρ (Z.t Q ^ m * f) ∈ (Q : Set Γ.L) := by
    rw [← hg.image]
    exact ⟨_, by simpa using h1, rfl⟩
  simpa [map_mul, map_pow] using h2

theorem le (hD : v622112) {M : v827334} (Γ : w233111 M) (ψ : M.K) (Z : v383891 Γ ψ)
    (hψ : Transcendental M.F ψ) :
    ∑ Q ∈ Z.S, w479348 M.v760515 Q (Γ.ρ (Z.t Q)) ≤ finrank M.F⟮ψ⟯ M.K := by
  have w257393 : ∀ Q ∈ Z.S, Over M.v760515 Q := Z.divisor.1
  have h := hD M Z.S (fun _ => Γ) (fun Q => Q.1) (fun Q => Z.A Q.1) ψ
    (fun Q => (Z.germ Q.1 (w257393 Q.1 Q.2)).1) ?_ hψ (fun Q => Z.t Q.1)
    (fun Q => (Z.germ Q.1 (w257393 Q.1 Q.2)).2)
  · rwa [Finset.sum_coe_sort Z.S (fun Q => w479348 M.v760515 Q (Γ.ρ (Z.t Q)))] at h
  · intro Q Q' h
    apply Subtype.ext
    have hQ := (Z.germ Q.1 (w257393 Q.1 Q.2)).1.image
    have hQ' := (Z.germ Q'.1 (w257393 Q'.1 Q'.2)).1.image
    have h' : Z.A Q.1 = Z.A Q'.1 := h
    rw [h'] at hQ
    exact SetLike.coe_injective (hQ.symm.trans hQ')

theorem v494659 (w386925 : w900437) (w143018 : w281528) (hG : v654409) (hP : w384643)
    (w319278 : w597018) (hE : v834990) (w178182 : v208295) {M : v827334} (Γ : w233111 M) (ψ : M.K)
    (Z : v383891 Γ ψ) (hψ : Transcendental M.F ψ) :
    finrank M.F⟮ψ⟯ M.K ≤ ∑ Q ∈ Z.S, w479348 M.v760515 Q (Γ.ρ (Z.t Q)) := by
  have w313712 : v510282 M.F M.K := M.function.1
  have hfin : FiniteDimensional M.F⟮ψ⟯ M.K := (w143018 M.F M.K w313712).1 ψ hψ
  obtain ⟨c, hc⟩ := w386925.slope M.F M.K ψ hψ hfin
  obtain ⟨c', hc'⟩ := hG M.v760515 Γ.L (w319278 M Γ).2.1
  have key : ∀ m : ℕ, (m * finrank M.F⟮ψ⟯ M.K : ℤ) - c ≤
      c' + m * ∑ Q ∈ Z.S, w479348 M.v760515 Q (Γ.ρ (Z.t Q)) := by
    intro m
    have hfd : FiniteDimensional M.F (w146028 M.F ψ m) := (hP M.F M.K w313712 ψ m hψ).1
    obtain ⟨E', w995898, w013780⟩ := w178182 M Γ (w146028 M.F ψ m) hfd
    obtain ⟨w271407, hsle⟩ := hc' (fun Q => Γ.ρ (Z.t Q)) Z.S m Z.divisor
    have hle : E' ≤ v658004 M.v760515 (fun Q => Γ.ρ (Z.t Q)) m := by
      intro y hy
      have hy' : y ∈ (E' : Set Γ.L) := hy
      rw [w995898] at hy'
      obtain ⟨f, hf, rfl⟩ := hy'
      exact bound hE Γ ψ Z hψ m f hf
    have h1 := Submodule.finrank_mono hle
    have h3 : (finrank M.F (w146028 M.F ψ m) : ℤ) ≤
        c' + m * ∑ Q ∈ Z.S, w479348 M.v760515 Q (Γ.ρ (Z.t Q)) := by
      exact_mod_cast w013780 ▸ h1.trans hsle
    have h2 := (abs_le.mp (hc m)).1
    linarith
  by_contra hlt
  rw [not_le] at hlt
  set d := ∑ Q ∈ Z.S, w479348 M.v760515 Q (Γ.ρ (Z.t Q))
  set n := finrank M.F⟮ψ⟯ M.K
  have hm := key (c.toNat + c' + 1)
  have hc0 : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hmul : ((c.toNat + c' + 1 : ℕ) : ℤ) * (d + 1) ≤ (c.toNat + c' + 1 : ℕ) * n := by
    exact_mod_cast Nat.mul_le_mul_left _ hlt
  push_cast at hm hmul
  nlinarith

end w433511

theorem w433511 : w493450 := by
  intro w386925 w143018 hG hP w319278 hE hD w178182 M Γ ψ Z hψ
  exact ⟨le_antisymm (w433511.le hD Γ ψ Z hψ)
      (w433511.v494659 w386925 w143018 hG hP w319278 hE w178182 Γ ψ Z hψ),
    fun m f hf => w433511.bound hE Γ ψ Z hψ m f hf⟩

end w439130.w285463
