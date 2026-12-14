import P.M83913
import P.M84750
import P.M11242
import P.M32743
import P.M40028

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace w439130.w705092.w541206.v476208

open w561424 w556349

variable {R : Type} [CommRing R] {g : ℕ}

private theorem w046648 (w740289 : IsUnit (small g : R)) {k : ℕ} (w532320 : 0 < k)
    (hk : k ≤ (4 * g + 2) ^ 4) : IsUnit (k : R) := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial w532320 hk
  have h2 : (small g : R) = k * c := by
    unfold small
    rw [hc]
    push_cast
    ring
  exact isUnit_of_mul_isUnit_left (h2 ▸ w740289)

private theorem w522463 {C : w569116 R g} (hg : 0 < g) (hC : C.v225906) : C.top < 2 * g := by
  unfold w569116.top
  rw [Finset.sup_lt_iff (by simp; omega)]
  intro i hi
  exact (hC.range i hi).2

private theorem w417747 (hS : v754175) {C D E : w569116 R g} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h1 : C.v463352 D 1 Φ)
    (h2 : D.v463352 E 1 Ψ) : C.v463352 E 1 (Φ.trans Ψ) := by
  refine ⟨?_, ?_⟩
  · simpa using (((hS.w700253 R).2 1).2 Φ h1.1).2.1 1 Ψ h2.1
  · rw [← h2.2, ← h1.2, Subalgebra.map_map]
    rfl

private theorem w181852 (k : ℕ) : w371391 k (single (-(k : ℤ)) (1 : R)) := by
  refine ⟨by simp, fun n hn => ?_⟩
  rw [HahnSeries.coeff_single_of_ne hn.ne]

private theorem w587082 (hS : v754175) (hL : w753846) {C : w569116 R g} (hg : 0 < g)
    (w740289 : IsUnit (small g : R)) (hC : C.v225906) (hE : C.v307400) (n : ℕ) (hn : 1 ≤ n) :
    ∃ b C', C.w864198 C.w658876 b C' ∧ C'.v307400 ∧
      ∀ h : Fin (2 * g), h.1 ∉ C.w658876 → 2 * g - h.1 < n → C'.v294300 h.1 = 0 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨C', hC'⟩ := w811906 hS hg w740289 hC hE 0 (fun _ _ => rfl)
    obtain ⟨Φ, hΦ, -⟩ := hC'.2.2.2
    exact ⟨0, C', hC', w122480 hS hC hE hC'.2.1 hC'.2.2.1 hΦ, fun h _ hh => by omega⟩
  | succ n hn ih =>
    obtain ⟨b, D, hSt, hDE, hz⟩ := ih
    by_cases hn2 : 2 * g < n
    · exact ⟨b, D, hSt, hDE, fun h hh hlt => hz h hh (by omega)⟩
    have w675665 := hSt.2.1
    have w105040 := hSt.2.2.1
    obtain ⟨Φ, hΦ, -⟩ := hSt.2.2.2
    have w750152 : D.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((hL R g C hg w740289 hC).1 _ _ _ hSt).1
    have w012884 : D.top = C.top := by unfold w569116.top; rw [w105040]
    have htop := w522463 hg hC
    have w513829 : IsUnit ((D.top + n : ℕ) : R) := by
      refine w046648 w740289 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine w046648 w740289 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    let β : Fin (2 * g) → R := fun h =>
      if 2 * g - h.1 = n ∧ h.1 ∉ C.w658876 then ↑w513829.unit⁻¹ * ((2 * g : ℕ) * D.v294300 h.1) else 0
    have w917293 : ∀ h : Fin (2 * g), h.1 ∈ D.w658876 → β h = 0 := fun h hh => by
      simp only [β, w105040 ▸ hh, not_true_eq_false, and_false, ite_false]
    obtain ⟨D', w602311⟩ := w811906 hS hg w740289 w675665 hDE β w917293
    obtain ⟨Ψ, hΨ, -⟩ := w602311.2.2.2
    have w290634 : C.v463352 D' 1 (Φ.trans Ψ) := w417747 hS hΦ hΨ
    have w978335 : D'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
      ((hL R g D hg w740289 w675665).1 _ _ _ w602311).1
    have w698570 : D'.w658876 = C.w658876 := w602311.2.2.1.trans w105040
    obtain ⟨b', hb', -⟩ := (hL R g C hg w740289 hC).2 D' (Φ.trans Ψ) w602311.2.1 w290634 w978335
    refine ⟨b', D', w698570 ▸ hb', w122480 hS hC hE w602311.2.1 w698570 w290634, fun h hh hlt => ?_⟩
    have w361625 : h.1 ∉ D.w658876 := w105040 ▸ hh
    have key := w796060 hS hg w740289 w675665 hDE w750152 n hn β (fun h' hlt' => by
      simp only [β]; rw [ite_eq_right_iff]; intro hc; omega) w602311 h w361625
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · rw [key.1 hlt]; exact hz h hh hlt
    · have w475049 := key.2 heq
      simp only [β, heq, hh, not_false_eq_true, and_self, ite_true] at w475049
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul, sub_self] at w475049
      exact (h2g.mul_right_eq_zero).mp w475049

theorem w142886 : w970710 := by
  intro hS hL R _ g C hg w740289 hC hE
  refine ⟨w807562.w550009 hg w740289 hC hE, ?_, ?_⟩
  · obtain ⟨b, C', hSt, w745764, hz⟩ := w587082 hS hL hg w740289 hC hE (2 * g + 1) (by omega)
    have hg' := hSt.2.2.1
    refine ⟨b, C', ⟨hSt, ⟨((hL R g C hg w740289 hC).1 _ _ _ hSt).1, fun h hh hng => ?_⟩,
      w807562.w550009 hg w740289 hSt.2.1 w745764⟩, w745764⟩
    exact hz ⟨h, hh⟩ (hg' ▸ hng) (by simp only; omega)
  · intro C' Φ hN hC' hN' w473837 w668883
    obtain ⟨b, hSt, w181837⟩ := (hL R g C hg w740289 hC).2 C' Φ hC' w668883 hN'.1
    rw [w473837] at hSt
    have w280708 : C'.top = C.top := by unfold w569116.top; rw [w473837]
    have htop := w522463 hg hC
    have w055743 : ∀ n : ℕ, ∀ h : Fin (2 * g), 2 * g - h.1 < n → b h = 0 := by
      intro n
      induction n with
      | zero => intro h hlt; omega
      | succ n ih =>
        intro h hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact ih h hlt
        by_cases w328243 : h.1 ∈ C.w658876
        · exact hSt.1 h w328243
        have hn : 1 ≤ n := by omega
        have w475049 := (w796060 hS hg w740289 hC hE hN.1 n hn b ih hSt h w328243).2 heq
        have e1 : C.v294300 h.1 = 0 := hN.2 h.1 h.2 w328243
        have e2 : C'.v294300 h.1 = 0 := hN'.2 h.1 h.2 (w473837 ▸ w328243)
        rw [e1, e2, mul_zero, zero_sub, eq_comm, neg_eq_zero] at w475049
        have w513829 : IsUnit ((C.top + n : ℕ) : R) := by
          refine w046648 w740289 (by omega) ?_
          have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
          omega
        exact (w513829.mul_right_eq_zero).mp w475049
    have hb : b = 0 := funext fun h => w055743 (2 * g + 1) h (by omega)
    have w044520 : C.v688623 b = single (-(2 * g : ℕ) : ℤ) 1 := by
      simp [w569116.v688623, hb, hN.1]
    have h2g : IsUnit ((2 * g : ℕ) : R) := by
      refine w046648 w740289 (by omega) ?_
      have h1 : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
      omega
    have hΦ : Φ = AlgEquiv.refl := (hS.root R (2 * g) _ (by omega) h2g (w181852 _)).unique
      ⟨w668883.1, w044520 ▸ w181837⟩ ⟨(hS.w700253 R).1, rfl⟩
    have w633072 : C'.ring = C.ring := by
      rw [← w668883.2, hΦ]
      exact Subalgebra.map_id C.ring
    exact ⟨(hS.w814691 R g C hC).2.2.1 C' hC' w473837 w633072, hΦ⟩

end w439130.w705092.w541206.v476208
