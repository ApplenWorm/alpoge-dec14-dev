import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w314802 : w587350 := by
  intro hS hA hR hO hK hC L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, w965006, w357076, -, -⟩ := hS L S
  obtain ⟨-, -, w456038, w475049, w303567, w824431, w353047, -⟩ := hK L S G e ζ lam D
  have hf : ∀ β ∈ S.w076362, S.w278090 (S.w278090 β) = β ∧ S.w278090 β ∈ S.w076362 := fun β hβ =>
    have hn := (mem_filter.1 hβ).1
    have h := (w357076 D.w093986 β hn).2 hβ
    ⟨(w965006 β hn h.1).2.2.1, h.2⟩
  have hfix : ∀ β : S.w931005, G.v050344 β.1 → G.π β = β := fun β h => by
    have := h.2.2 β.2
    rwa [((hA L _ (S.X β.1)).1 β.2).1] at this
  have hΛ : 0 < lam β + lam (S.w278090 β) := Nat.add_pos_left (D.len β (mem_filter.1 hβ).1).1 _
  have he : (0 : ℝ) < e := by exact_mod_cast D.pos
  obtain ⟨c1, -⟩ := hC L S G e ζ lam D β hβ
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun h h1 h2 => ?_⟩
  · have := c1 1 1 1 (hfix β h1) h1 h2
    rw [((hA L _ (S.X _)).1 _).2, ((hA L _ (S.X _)).1 _).2, one_mul, one_mul] at this
    rw [w282760, one_le_div he]
    exact_mod_cast Nat.le_of_dvd hΛ (D.prim.dvd_of_pow_eq_one _ this.symm)
  · rw [← (hf _ ((w475049 β).2.2 hβ)).1, w303567 β hβ, hfix _ h, (hf β hβ).1]
  · have h0 : (G.π ^ 2) β = β ∧ (G.π ^ 2) (S.w278090 β) = S.w278090 β := by
      rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← w303567 β hβ]
      by_cases h3 : G.π β = β
      · rw [h3, h3, ← w303567 β hβ, h3]
        exact ⟨rfl, rfl⟩
      · have h4 : G.π β = S.w278090 β := by_contra fun h4 => h (mem_filter.2 ⟨hβ, h3, h4⟩)
        rw [h4, ← w303567 β hβ, h4, (hf β hβ).1, h4]
        exact ⟨rfl, rfl⟩
    have one : ∀ γ ∈ S.w076362, (G.π ^ 2) γ = γ → (G.v050344 γ.1 ∨ S.d γ.1 < 5000) →
        ∃ φ n, G.w588642 2 γ.1 φ ∧ 0 < n ∧ n ≤ 80000 ∧ w645499 φ γ.2 ^ n = 1 := fun γ hγ h5 w911673 => by
      obtain ⟨φ, hφ⟩ := w824431 2 γ.1 (by rw [← (w456038 2 γ).1, h5])
      have hp := (w353047 2 _ φ hφ).2.2 (mem_filter.1 hγ).2
      have hfin : IsOfFinOrder φ := isOfFinOrder_iff_pow_eq_one.2 ⟨e, D.pos, hp.pow⟩
      have ha : v089970 φ γ.2 = γ.2 := by
        have := (hφ.2.2 γ.2).symm.trans h5
        obtain ⟨i, P⟩ := γ
        simpa using this
      refine ⟨φ, orderOf φ, hφ, hfin.orderOf_pos, ?_, (hR L _ φ _ hfin ha).pow_eq_one⟩
      rcases w911673 with w911673 | w911673
      · rw [← (w353047 2 _ φ hφ).1 _ ((w353047 1 _ 1 w911673).2.1 2), one_pow, orderOf_one]
        norm_num
      · have : orderOf φ ≤ 16 * (S.d γ.1).toNat := hO L _ _ _ φ e ζ _ _ hp
        omega
    obtain ⟨φ, n, a1, a2, a3, w560602⟩ := one β hβ h0.1 h1
    obtain ⟨φ', n', w747348, w583709, w462446, w810668⟩ := one _ (hf β hβ).2 h0.2 h2
    have h7 : ζ ^ (2 * (lam β + lam (S.w278090 β)) * (n * n')) = 1 := by
      rw [pow_mul, ← c1 2 φ φ' h0.1 a1 w747348, mul_pow, pow_mul, w560602, mul_comm n, pow_mul, w810668]
      simp
    have w376869 := Nat.le_of_dvd (by positivity) (D.prim.dvd_of_pow_eq_one _ h7)
    have w004267 : e ≤ (lam β + lam (S.w278090 β)) * 10 ^ 11 := by
      have := Nat.mul_le_mul_left (2 * (lam β + lam (S.w278090 β))) (Nat.mul_le_mul a3 w462446)
      omega
    rw [w282760, div_le_div_iff₀ (by norm_num) he, one_mul]
    exact_mod_cast w004267

end w439130.w902588.w526801
