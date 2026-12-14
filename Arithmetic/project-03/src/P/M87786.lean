module
public import P.M91212

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype

namespace w788409

theorem w211533 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : w536890 e t) (he : e ≤ e') :
    w536890 e' t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, h0⟩

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem w628912 {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : v717034 s ρ w θ u v n) {S : Type} [Field S] {t : Fin (n + 2) → S} {y : S}
    (hΔ : aeval t π.Δ ≠ 0) (hF : π.F.eval₂ (aeval (R := ℤ) t).toRingHom y = 0)
    (hnum : (π.num none).eval₂ (aeval (R := ℤ) t).toRingHom y = aeval t π.Δ) : t ≠ 0 := by
  rintro rfl
  have hz : ∀ (p : MvPolynomial (Fin (n + 2)) ℤ) (d : ℕ), p.IsHomogeneous d → 0 < d →
      aeval (0 : Fin (n + 2) → S) p = 0 := by
    intro p d hp hd
    rw [show (0 : Fin (n + 2) → S) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq, hp.coeff_eq_zero (d := 0) (by simp; omega), map_zero]
  have hN : 0 < π.F.natDegree := by
    by_contra h0
    have h1 : π.F = 1 := π.monic.1.natDegree_eq_zero.1 (by omega)
    rw [h1, Polynomial.eval₂_one] at hF
    exact one_ne_zero hF
  have hy : y = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_eq_zero] at hF
    · have : y ^ π.F.natDegree = 0 := by simpa [π.monic.1.coeff_natDegree] using hF
      exact (pow_eq_zero_iff hN.ne').1 this
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hz _ _ (π.homogeneous.2.1 i hi.le) (Nat.mul_pos (by omega) π.ne_zero.1)
      simp [this]
  subst hy
  rw [Polynomial.eval₂_at_zero] at hnum
  apply hΔ
  rw [← hnum]
  rcases π.homogeneous.2.2 none 0 with h | ⟨d, hd, h⟩
  · simp [h]
  · simpa using hz _ d h (by simp at hd; omega)

theorem w708520 (hC : w986793) (hS : w989306) (hE : w621228)
    (hH : w098168) : w788409 := by
  intro w875129 G G' hL hT hSB w647901 E s ρ b ι α β γ _ _ _ _ _ w θ u v T w977455 hcard hy h1 hu w573381 w201916 F _ _ x w795580 hx
  have hG := hL.1
  obtain ⟨n, ⟨π⟩⟩ := w647901 E s ρ ι α β γ w θ u v T w977455 (by omega) hy h1 hu w573381
  have w092569 := w875129 ι α β γ E.K s (G s) ρ b n w θ u v π h1 w201916
  obtain ⟨a₀, ha₀⟩ := h1
  by_cases hoff : aeval x π.off = 0
  · left
    refine w211533 (hE G E s (G s) ι w (θ ∘ T) π.off F x hG hT.1 w977455 hy π.size.2.2.2.2.2.2
      π.ne_zero.2.2.2.2 hx hoff) ?_
    have h2 : s + G s ≤ G^[2] s := hG.v707039 (hG.w016201 1 s) le_rfl
    exact ((hG.w907279 3 h2).trans (hG.w324033 (by norm_num) le_rfl)).trans (hL.2 s)
  right
  obtain ⟨t, y, hΔ, w298432, hnum⟩ := π.w069986 F x hx hoff
  obtain ⟨i₀, j₀, w167635⟩ := π.point
  have hx' : ∀ o, ((Units.mk0 _ hΔ)⁻¹ : Fˣ).1 * (π.num o).eval₂ (aeval (R := ℤ) t).toRingHom y = o.elim 1 x := by
    intro o
    rw [hnum o, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  obtain ⟨-, hunit, w745081, -⟩ := w167635 F t y (Units.mk0 _ hΔ) rfl w298432
  simp only [hx', Option.elim, one_mul] at hunit w745081
  have hu0 : x (u i₀) ≠ 0 := fun h => by simp [h] at hunit
  have w961853 : x (v j₀) ≠ 0 := fun h => by simp [h] at hunit
  have hθ₀ : x (θ a₀) = 1 := by
    have := hx (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using this
  have w197245 : π.F.derivative.eval₂ (aeval (R := ℤ) t).toRingHom y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 π.separable
    have := congrArg (Polynomial.eval₂ (aeval (R := ℤ) t).toRingHom y) hac
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, w298432, h0, mul_zero,
      add_zero] at this
    exact hΔ (by simpa using this.symm)
  have w846707 : t ≠ 0 := w628912 π hΔ w298432 (by rw [hnum none]; simp)
  have hwt : π.wt ≤ G s := by have := π.size.1; omega
  have w921596 : π.F.natDegree ≤ G s := π.size.2.1.1
  have hm : 0 < s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ 2 ^ G s := Nat.one_le_two_pow
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have w123472 := hS ι α β γ E.K (G s) ρ b n (s + 1) (s + 2 ^ G s) w θ u v π ⟨a₀, ha₀⟩ hm w092569
  have w712974 := hC ι α β γ E.K (G s) ρ n (s + 1)
    (w162796 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt))
    w θ u v π (Nat.le_add_right _ _)
  have w252779 := hSB _ 1 (s + 1) _ _ _ w712974 one_pos (by omega) (by omega) (by omega) w123472 s ρ (by omega)
  have w070888 : (π.v439092 (s + 1)).w071940 t (fun _ => y) = Sum.elim t fun _ => y := by
    funext l; cases l <;> rfl
  have hrel : ∀ P ∈ (π.v439092 (s + 1)).I, aeval ((π.v439092 (s + 1)).w071940 t fun _ => y) P = 0 := by
    intro P hP
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hP
    rw [w070888]
    erw [map_mul, w914806, w298432, mul_zero]
  have w550506 : ∃ c, aeval ((π.v439092 (s + 1)).w071940 t fun _ => y) ((π.v439092 (s + 1)).Δ c) ≠ 0 := by
    refine ⟨(), ?_⟩
    rw [w070888]
    show aeval _ (rename Sum.inl π.Δ * w509864 (Polynomial.derivative π.F)) ≠ 0
    erw [map_mul, aeval_rename, w914806, Sum.elim_comp_inl]
    exact mul_ne_zero hΔ w197245
  have hW : (fun f => aeval ((π.v439092 (s + 1)).w071940 t fun _ => y) ((π.v439092 (s + 1)).W f)) =
      fun f : γ × α => (aeval t π.Δ * x (v f.1) * (aeval t π.Δ * x (θ f.2))) ^ (s + 1) := by
    funext f
    rw [w070888]
    show aeval _ ((w509864 (π.num (some (v f.1))) * w509864 (π.num (some (θ f.2)))) ^ (s + 1)) = _
    erw [map_pow, map_mul, w914806, w914806, hnum, hnum]
    rfl
  have hB := w252779 F F w795580 t (fun _ => y) hrel w550506 w846707
  rw [hW] at hB
  simp only [Nat.cast_one, one_mul] at hB
  have hK := hH F ι α β γ (n + 2) ρ (G s) (s + 1) x θ u v t π.ℓ (aeval t π.Δ) (1 / (ρ + 1 : ℝ))
    (G (w162796 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt) + s + ρ))
    hΔ ⟨a₀, by rw [hθ₀]; exact one_ne_zero⟩ (fun h => hu0 (congrFun h i₀)) (fun h => w961853 (congrFun h j₀)) hm
    (by positivity) (le_of_eq (one_div_mul_cancel (by positivity))) (by positivity) π.size.2.2.2.2.1 (fun j => by rw [w745081 j]; simp [w335257]) hB
  have s1 : s ≤ G^[1] s := hG.w016201 1 s
  have g1 : G s ≤ G^[1] s := le_rfl
  have c1 : 2 ≤ G^[1] s := le_trans (by omega) (hG.w188650 s)
  have w475049 : 1000 ≤ G^[2] s := hG.w397981 s
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun h hij => hG.up h hij
  have w206190 : G (w162796 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
      + s + ρ) ≤ G^[12] s := by
    have e1 : 2 ^ G s ≤ G^[2] s := hG.w089393 g1
    have e2 : s + 1 ≤ G^[2] s := hG.v707039 s1 (le_trans (by norm_num) c1)
    have w694113 : b * (s + 1) ≤ G^[3] s := hG.v904578 (U (le_trans (by omega) s1) (by norm_num)) e2
    have w033666 : π.F.natDegree * π.wt ≤ G^[2] s := hG.v904578 (w921596.trans g1) (hwt.trans g1)
    have w574061 : s + 2 ^ G s ≤ G^[3] s := hG.v707039 (U s1 (by norm_num)) e1
    have w727708 : s + 2 ^ G s + b * (s + 1) ≤ G^[4] s := hG.v707039 w574061 w694113
    have hp0 : s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt ≤ G^[5] s := hG.v707039 w727708 (U w033666 (by norm_num))
    have f1 : 3 * G s ≤ G^[3] s := hG.v904578 (le_trans (by norm_num) w475049) (U g1 (by norm_num))
    have f2 : 3 * G s + 3 ≤ G^[4] s := hG.v707039 f1 (U (le_trans (by norm_num) w475049) (by norm_num))
    have w207706 : (3 * G s + 3) ^ 2 ≤ G^[5] s := hG.v049081 f2 (U (le_trans (by norm_num) w475049) (by norm_num))
    have w816711 : s + 1 + 1 ≤ G^[3] s := hG.v707039 e2 (le_trans (by norm_num) w475049)
    have w337210 : (s + 1 + 1) * (3 * G s + 3) ^ 2 ≤ G^[6] s := hG.v904578 (U w816711 (by norm_num)) (U w207706 (by norm_num))
    have w182488 : 2 ^ ((s + 1 + 1) * (3 * G s + 3) ^ 2) ≤ G^[7] s := hG.w089393 w337210
    have w544219 : card γ * card α ≤ G^[2] s := hG.v904578 (le_trans (by omega) s1) (le_trans (by omega) s1)
    have hcone : w162796 (G s) (s + 1) (card γ * card α) ≤ G^[8] s := hG.v707039 (U w544219 (by norm_num)) w182488
    have hN := hG.v707039 hcone (U hp0 (by norm_num))
    have w004267 := hG.v707039 hN (U s1 (by norm_num))
    have w754179 := hG.v707039 w004267 (U (show ρ ≤ G^[1] s from le_trans (by omega) s1) (by norm_num : 1 ≤ 8 + 1 + 1))
    exact hG.v073861 w754179
  generalize G (w162796 (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
    + s + ρ) = C0 at hK w206190
  have w083233 : s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) ≤ G' s := by
    have w456038 : s * (s * s) ≤ G^[3] s := hG.v904578 (U s1 (by norm_num)) (hG.v904578 s1 s1)
    have w119288 : 2 * (s * (s * s)) ≤ G^[4] s := hG.v904578 (le_trans (by norm_num) (U w475049 (by norm_num))) w456038
    have w303567 : 2 * (G s + 1) ≤ G^[3] s :=
      hG.v904578 (le_trans (by norm_num) w475049) (hG.v707039 g1 (le_trans (by norm_num) c1))
    have w824431 : C0 + 2 * (s * (s * s)) ≤ G^[13] s := hG.v707039 w206190 (U w119288 (by norm_num))
    have w353047 : C0 + 2 * (s * (s * s)) + 2 * (G s + 1) ≤ G^[14] s := hG.v707039 w824431 (U w303567 (by norm_num))
    have w629055 := hG.v904578 (U s1 (by norm_num)) w353047
    exact (w629055.trans (hG.w324033 (by norm_num) le_rfl)).trans (hL.2 s)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hK
  refine hK.trans (add_le_add le_rfl ?_)
  have w439582 : card (β × α × α) ≤ s * (s * s) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have l1 : Real.log (card (β × α × α)) ≤ ((s * (s * s) : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast w439582)
  have w079641 : Real.log ((G s : ℝ) + 1) ≤ ((G s + 1 : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by push_cast; rfl)
  have w702372 : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have w166225 : 0 ≤ Real.log ((G s : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (G s) : (0 : ℝ) ≤ G s)])
  calc (finrank ℚ F : ℝ) * ((C0 : ℝ) + 2 * Real.log (card (β × α × α)) + 2 * Real.log ((G s : ℝ) + 1))
      ≤ (s : ℝ) * ((C0 : ℝ) + 2 * ((s * (s * s) : ℕ) : ℝ) + 2 * ((G s + 1 : ℕ) : ℝ)) :=
        mul_le_mul (by exact_mod_cast w795580) (by linarith) (by positivity) (by positivity)
    _ = ((s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ G' s := by exact_mod_cast w083233

end w788409

end w439130.w611278.w960669
