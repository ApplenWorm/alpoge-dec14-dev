import P.M15758
import P.M84038
import P.M43173
import P.M16447
import P.M80089
import P.M80863
import P.M27034
import P.M02584

namespace w595962

open w242173.K Matrix

open w277889 Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem w769579.w973394 (hP : w824741) (hA : w038650) (hC : w775907) (hB : w449432)
    (hE : w735769) (h : w769579 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    w355689 g N M (w023460 (w211005 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine w343493 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β w976298 hχ hα hu hw => ?_
  have ha : v154270 M (v422919 M l) 0 := w109969.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := w014242 hP hM h₂ hN ha χ
  have red : ∀ Ω, w421579 Ω → ∃ s ξ, v348260 M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      v220501 N M (v422919 M l) χ (w324956 Ω) = c • v220501 N M (v422919 M l) χ ((δ s).w733528 (v348260 M ξ)) := fun Ω w976298 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω w976298
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' w976298 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := w615091 hM (h.w499241 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.w499241 _ hF) ▸ h₃.w212198 hP w976298 (h.w499241 _ hF)⟩
  have back : ∀ s Ω', w421579 Ω' → ∃ Ω, w421579 Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      v220501 N M (v422919 M l) χ ((δ s).w733528 Ω') = c • v220501 N M (v422919 M l) χ (w324956 Ω) := fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.w212198 (N := N) (a := v422919 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (w315044 g N M) S (w211005 g M R) :=
    { domain := {ξ | w421579 (v348260 M ξ)}
      reduced := {ξ | v348260 M ξ ∈ F}
      value := fun s ξ => v220501 N M (v422919 M l) χ ((δ s).w733528 (v348260 M ξ))
      pos := by unfold w211005; positivity
      w455934 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      w323271 := card.trans (by unfold w211005; omega)
      isOpen := w187598
      isPreconnected := w487032
      w633720 := fun ξ hξ => h.w499241 _ hξ
      w270036 := fun ξ hξ t ht => w048728 hξ ht
      w148789 := fun s i => (w702268 hP hE hM h₂ hN ha i).mono (by unfold w211005; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.w212198 (N := N) (a := v422919 M l) (χ := χ) hP h₁ h₃
        obtain ⟨w005195, rfl⟩ := w615091 hM h₃.1
        exact ⟨w005195, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', w005195, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', w005195, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.w258963 _ hξ).shift hR (B := w211005 g M R) (by unfold w211005; omega) ht
        refine ⟨k.v458770 (by positivity), fun s => (w789281 hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.w500027 (a := v422919 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (w345416 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ w561475 g * w345416 g M R ≤ w211005 g M R by unfold w211005; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ w211005 g M R := by unfold w211005; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω w976298
  refine w070694 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.w499241 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤ (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have w305471 : ∀ᶠ t : ℂ in 𝓝 0, w421579 (v348260 M (ξ + t • v)) :=
      line.continuousAt.eventually (w187598.mem_nhds (by simpa using h.w499241 _ hξ))
    refine w526190 hM (h.w752385 (a := v422919 M l) (χ := χ) (γ := δ s) (c := c)
      hP hM h₂ hN hξ (w587005 v)
      (by simpa only [w945310] using w305471) (fun b => ?_)
      (h.w982064 hP hA hC hM h₂ hN (h.w499241 _ hξ)) fun j => by simp only [← w945310]; exact hd j)
    have w464246 := (hE g M b none).choose_spec.1.v950055 w187598 _ w305471.self_of_nhds
    refine (w464246.differentiableAt.comp 0 line).congr_of_eventuallyEq (w305471.mono fun t ht => ?_)
    simp only [← w945310, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.w512830 (a := v422919 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, w118076 hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.w982064 hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem w323628 : w265983 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := v579139
  refine ⟨N, fun g M => w023460 (w211005 g M (R g)), h₁, w993052.comp
    (w549644 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.w751606 w814561 w503005 h₃, fun M hM hN =>
    hF.w973394 w814561 w503005 w359012 w412323 w048753 h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end w595962
