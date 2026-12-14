import P.M20782
import P.M74939
import P.M53314
set_option autoImplicit false

open MvPolynomial w341306
namespace w675311
open w999620

theorem w999620.w187845 {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : w141595 s N d → A) (y : w141595 s N d → B) (h : ∀ i, f (x i) = y i) :
    map f (w770926 x) = w770926 y := by
  unfold w770926
  rw [map_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, h]

theorem w999620.w504903 (k : w416430) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : w141595 s N d → A) (y : w141595 s N d → B)
    (h : ∀ i, f (x i) = y i) : w910061 f (w553143 d (w770926 x)) = w553143 d (w770926 y) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold w910061
  rw [coeff_map, he, he, ← w187845 f x y h, coeff_map]

theorem w771108 : w566127 → w341306.w625984 → w202802 → w933728 → w183831 → w733139 := by
  intro k w281353 gg w097175 st s N n d a b r
  obtain ⟨c, hc⟩ := st (w141595 s N d) (fun c L _ _ y => ∀ H : ℝ, Module.finrank ℚ L ≤ r → 1 ≤ H → w371974 n d a b (w770926 y) → (∀ α, v489348 H (y α)) →
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ c * H ^ c ∧ ∀ O : ValuationSubring L, O.valuation (D : L) = 1 → w805518 n d a b O (w770926 y))
    (fun c c' l L _ _ y h H h1 h2 h3 h4 => (h H h1 h2 h3 h4).imp fun D p => ⟨p.1, p.2.1.trans (mono h2 l l), p.2.2⟩) fun K _ _ x hx => by
      obtain ⟨A₀, _, _, _, _, _, π, w592866, p1, p2⟩ := v929462 x hx
      have ne : ∀ P, π P ≠ 0 → aeval x (map (algebraMap ℤ ℚ) P) ≠ 0 := fun P h => by
        rw [aeval_map_algebraMap, ← p1]
        exact (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).2 h
      have rel : ∀ (L : Type) [Field L] [NumberField L] (y : w141595 s N d → L), (∀ P : MvPolynomial (w141595 s N d) ℚ, aeval x P = 0 → aeval y P = 0) →
          ∀ P : MvPolynomial (w141595 s N d) ℤ, aeval x P = 0 → aeval y P = 0 := fun L _ _ y h P e =>
        (aeval_map_algebraMap ℚ y P).symm.trans (h _ ((aeval_map_algebraMap ℚ x P).trans e))
      have x0 : ∀ i, algebraMap A₀ K (π (X i)) = x i := fun i => (p1 _).trans (aeval_X _ _)
      by_cases g : w371974 n d a b (w770926 x)
      swap
      · obtain ⟨u, u0, hu⟩ := gg s N n d a b A₀ K (w770926 fun i : w141595 s N d => π (X i)) ((k.w547636 s N A₀ 0).2.2.2.2.1 d _).1
        obtain ⟨P, rfl⟩ := w592866 u
        refine ⟨_, 0, ne P u0, fun L _ _ y h1 h2 H _ _ h3 _ => (g ?_).elim⟩
        obtain ⟨φ, hφ⟩ := p2 L y (rel L y h1)
        rw [aeval_map_algebraMap, ← hφ] at h2
        rw [← w187845 φ (fun i => π (X i)) y fun i => (hφ _).trans (aeval_X _ _)] at h3
        rw [← w187845 _ _ x x0]
        exact hu L φ h2 h3
      obtain ⟨T₁, f₁, t₁⟩ := k.w780749 N n d a b K _ _ g.nice.1
      obtain ⟨T₂, f₂, t₂⟩ := k.w788902 N K _ _ g.nice.2.1
      obtain ⟨α₀, a0⟩ : ∃ α, x α ≠ 0 := by_contra fun h => g.ne (Finset.sum_eq_zero fun α _ => by
        rw [not_not.1 fun e => h ⟨α, e⟩, monomial_zero])
      obtain ⟨u, u0, A, _, j, e, e1, e2, w694113, w033666⟩ := v807956 A₀ (insert (x α₀)⁻¹ (T₁ ∪ T₂)) ((f₁.union f₂).insert _)
      obtain ⟨P, rfl⟩ := w592866 u
      have x1 : ∀ i, e (j (π (X i))) = x i := fun i => (w694113 _).trans (x0 i)
      have fa := t₁ A e _ e1 (fun t m => e2 (Or.inr (Or.inl m))) (w504903 k.w553143 e _ x x1)
      have sp := t₂ A e _ e1 (fun t m => e2 (Or.inr (Or.inr m))) (w504903 k.w553143 e _ x x1)
      obtain ⟨v, w573381⟩ := e2 (Set.mem_insert _ _)
      have un : j (π (X α₀)) * v = 1 := e1 (by rw [map_mul, x1, w573381, map_one, mul_inv_cancel₀ a0])
      obtain ⟨c, hc⟩ := w236842 P
      obtain ⟨c', hc'⟩ := v952775 c r
      refine ⟨_, c', ne P u0, fun L _ _ y h1 h2 H hr hH _ h4 => ?_⟩
      rw [aeval_map_algebraMap] at h2
      obtain ⟨B, w971503, w643057, w101995⟩ := hc' H hH
      have hB : ∀ ι : L →+* ℂ, ‖ι (aeval y P)‖ ≤ B := fun ι => by
        rw [v284890]; exact (hc _ H hH fun i => (h4 i).2 ι).trans w643057
      obtain ⟨D, w109557, ⟨z, w617143, w020316⟩, D1⟩ := w341306.w561525.w225675 hr (int (fun i => (h4 i).1) P) h2 w971503 hB
      obtain ⟨ι⟩ : Nonempty (L →+* ℂ) := inferInstance
      refine ⟨D, w109557, ((D1 ι).trans (mul_le_mul_of_nonneg_right (hB ι) (pow_nonneg (zero_le_one.trans w971503) r))).trans w101995, fun O hO => ?_⟩
      have mem : ∀ w : L, IsIntegral ℤ w → w ∈ O := fun w h =>
        (w281353.1 L 1 w one_pos).2 ⟨0, by rw [pow_zero, one_mul]; exact h⟩ O (by rw [Nat.cast_one, map_one])
      obtain ⟨y', hy⟩ : ∃ y' : w141595 s N d → O, ∀ i, O.subtype (y' i) = y i := ⟨fun i => ⟨y i, mem _ (h4 i).1⟩, fun _ => rfl⟩
      have ev : ∀ Q : MvPolynomial (w141595 s N d) ℤ, O.subtype (aeval y' Q) = aeval y Q := fun Q => by rw [v284890, funext hy]
      obtain ⟨φ, hφ⟩ := p2 O y' fun Q q => O.subtype_injective ((ev Q).trans ((rel L y h1 Q q).trans (map_zero _).symm))
      obtain ⟨ψ, hψ⟩ := w033666 O φ (by
        rw [w020316, ← ev] at hO
        rw [hφ]
        exact v791575 O _ ⟨z, mem z w617143⟩ hO)
      have w223984 : ∀ i, ψ (j (π (X i))) = y' i := fun i => (hψ _).trans ((hφ _).trans (aeval_X _ _))
      obtain ⟨g1, -, -, g2⟩ := (k.gen N A _ (w553143 d (w770926 fun i : w141595 s N d => j (π (X i))))).2.2.2 O ψ
      have fa' := g2 n d a b fa
      have w609610 := ((k.sat N A _).2.2.2.2.2.2 O ψ).2.2.2.1 sp
      rw [← g1] at w609610
      rw [w504903 k.w553143 ψ _ y' w223984] at fa' w609610
      have om : ∀ t : O, O.subtype t ∈ O ∧ (IsUnit t → O.valuation (O.subtype t) = 1) := fun t => ⟨t.2, (O.valuation_eq_one_iff t).1⟩
      refine ⟨⟨fun α => ?_, α₀.1, ?_⟩, gen (w553143 d (w770926 y')), ?_, w097175 N _ O _ _ fa'.2.1 w609610, fa'.2.2⟩
      · rw [← w187845 O.subtype y' y hy, coeff_map]
        exact (om _).1
      · rw [((k.w547636 s N L 0).2.2.2.2.1 d y).2, ← hy]
        exact (om _).2 (IsUnit.of_mul_eq_one (ψ v) (by rw [← w223984, ← map_mul, un, map_one]))
      · unfold w001567
        rw [← ((k.gen N O _ (w553143 d (w770926 y'))).2.2.2 L O.subtype).1, w504903 k.w553143 O.subtype y' y hy]
  refine ⟨c, fun L _ _ F H h1 h2 h3 h4 => ?_⟩
  have e := ((k.w547636 s N L F).2.2.2.1 d h3.w248965).2.2.2
  have := hc L (fun α : w141595 s N d => F.coeff α.1) H h1 h2 (by rwa [e]) fun α => h4 α.1
  rwa [e] at this

end w675311
