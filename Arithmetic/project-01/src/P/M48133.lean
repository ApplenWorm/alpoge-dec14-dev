import P.M82975
import P.M85387

set_option autoImplicit false
open MvPolynomial NumberField
namespace w341306
open w493630
theorem w150683 : w629461 → w711768 → w996879 → w101886 → w562887 → w144199 → w535222 → w689779 := by
  intro w221971 w582664 gi fb w941228 sh sp n d K _ _ x d3 top
  obtain ⟨e⟩ := w221971 n d
  obtain ⟨ψ, w113447⟩ : ∃ ψ : Fin e.s → MvPolynomial (w276638 n d) ℚ, ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : w276638 n d → F), O.valuation (d : F) = 1 →
      (w966096 O (w596710 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := ⟨fun l => val (w596710 X) (e.φ l), fun F _ _ O y h => by
    refine (gi n d e F O (w596710 y) (hom y) h).trans (and_congr v888293 (exists_congr fun l => Eq.congr_left (congrArg _ ?_)))
    refine Eq.trans (congrArg (val · _) ?_) (((w582664 n _ (w596710 X)).2.2.2.2.2.1 F (aeval y : MvPolynomial _ ℚ →ₐ[ℚ] F).toRingHom).2.2.2.1 _)
    exact ((map_sum _ _ _).trans (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (aeval_X y α)))).symm⟩
  have w514042 : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => w654060.2 ⟨h, trivial, trivial⟩
  have d0 : d ≠ 0 := by omega
  by_cases z : ∃ l, aeval x (ψ l) ≠ 0
  swap
  · refine ⟨1, by simp, fun r => ⟨0, fun F _ _ N y _ w314287 go h _ => ?_⟩⟩
    obtain ⟨l, u⟩ := ((w113447 F ⊤ y (w514042 (Nat.cast_ne_zero.2 d0))).1 (go ⊤ (w514042 (Nat.cast_ne_zero.2 w314287.ne')))).2
    exact (z ⟨l, mt (h _) (w654060.1 u).1⟩).elim
  have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
      (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
    simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, w654060]
    exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, v509008 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
  obtain ⟨F₀, w772004, w942729⟩ := (w113447 K ⊤ x (w514042 (Nat.cast_ne_zero.2 d0))).2 ⟨fun _ => trivial, z.imp fun _ => w514042⟩
  replace w942729 := ((w582664 n _ F₀).2.2.2.2.2.1 K (⊤ : ValuationSubring K).subtype).2.2.2.2 w942729
  rw [w772004] at w942729
  obtain ⟨p, m, τ, f, g, ind, w085608, al, fr⟩ := fb n d ℚ K (w596710 x) _ d3 (hom x) w942729 ((Set.toFinite _).image _) fun T u O o v => ⟨w596710 x, 1,
    (w113447 K O x (w654060.2 ⟨Nat.cast_ne_zero.2 d0, natCast_mem O d, by simpa using o (d : ℚ)⁻¹⟩)).2 ((tt O o).1 ⟨T, u, v⟩), (w582664 n _ _).1.symm⟩
  obtain ⟨u₀, w, u0, hw, h1⟩ := w941228 K _ e.s p m x ψ τ f top z ind w085608 fun O o => by
    simpa only [tt O o] using fr O o
  choose Q hQ using fun α => den (k := ℚ) (al α)
  obtain ⟨u, u1, h2⟩ := sp n d p K x τ g Q u₀ w top hw hQ
  refine ⟨u * u₀, by rw [map_mul]; exact mul_ne_zero u1 u0, fun r => ?_⟩
  obtain ⟨a, h1⟩ := h1 r
  obtain ⟨b, h2⟩ := h2 r
  obtain ⟨c, w910061, h3⟩ := v952775 a (Nat.pos_of_ne_zero d0) b
  refine ⟨c, fun F _ _ N y hr w314287 go h ne => ?_⟩
  obtain ⟨H, H1, l1, w079641⟩ := h3 N |(discr F : ℝ)| w314287 (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have w097175 : ∀ {L : Type} [Field L] {A B : ℝ} {t : L}, A ≤ B → v074912 A t → v074912 B t := fun l s => ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩
  obtain ⟨L, _, _, _, g', rk, s⟩ := h2 F y H hr H1 h ne fun j => w097175 (l1 _ (h1 F y (N * d) hr (Nat.mul_pos w314287 (Nat.pos_of_ne_zero d0)) h
    (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (w113447 F O y (w951490 (mul_comm N d ▸ v))).1 (go O (w951490 v))) j)) (sh F _).1
  exact ⟨L, _, ‹_›, _, g', rk.trans w910061, fun α => w097175 w079641 (s α)⟩
end w341306
