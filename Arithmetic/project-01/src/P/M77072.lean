import P.M20782
import P.M85387
set_option autoImplicit false

open MvPolynomial NumberField w341306

namespace w675311
namespace w406144
open w341306.w493630

theorem w187845 {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : w141595 s N d → A) : map f (w770926 x) = w770926 fun α => f (x α) :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_monomial _ _ _)

attribute [local irreducible] w141595 w770926 w547636

theorem w097175 {L : Type} [Field L] {A B : ℝ} {t : L} (l : A ≤ B) (s : v074912 A t) : v074912 B t :=
  ⟨s.1.imp fun _ k => ⟨k.1, k.2.1.trans l, k.2.2⟩, fun ι => (s.2 ι).trans l⟩

theorem v187697 (w582664 : w800738) {s N n d a b : ℕ} {θ : v821188 N (v167553 s N d)} (𝒞 : v943885 s N n d a b θ) {K : Type} [Field K] [CharZero K]
    (x : w141595 s N d → K) (top : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (w951349 : ¬ 𝒞.P K (w770926 x)) :
    ∃ u : MvPolynomial (w141595 s N d) ℚ, aeval x u ≠ 0 ∧ ∀ (F : Type) [Field F] [CharZero F] (y : w141595 s N d → F),
      (∀ P : MvPolynomial (w141595 s N d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 → ¬ 𝒞.P F (w770926 y) := by
  let f : MvPolynomial (w141595 s N d) ℚ →+* K := (aeval x : MvPolynomial (w141595 s N d) ℚ →ₐ[ℚ] K).toRingHom
  letI : Algebra (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have am : ∀ P, algebraMap (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K (Ideal.Quotient.mk _ P) = aeval x P := fun P => RingHom.kerLift_mk f P
  haveI := RingHom.ker_isPrime f
  haveI : CharZero (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) := RingHom.charZero (RingHom.kerLift f)
  haveI : FaithfulSMul (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective f)
  haveI : IsFractionRing (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x z).1 (top.ge trivial)
    exact ⟨Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ q, by rw [am, am, e]⟩
  obtain ⟨u, u0, hu⟩ := 𝒞.w630204 (MvPolynomial (w141595 s N d) ℚ ⧸ RingHom.ker f) K (w770926 fun α => Ideal.Quotient.mk _ (X α))
    ((w582664 s N _ 0).2.2.2.2.1 d _).1
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  refine ⟨u, fun z => u0 (Ideal.Quotient.eq_zero_iff_mem.2 z), fun F _ w684624 y h ne p => w951349 ?_⟩
  have r := hu F (Ideal.Quotient.lift _ (aeval y : MvPolynomial (w141595 s N d) ℚ →ₐ[ℚ] F).toRingHom fun P m => h P m) ne w684624 (by
    rw [w187845]
    exact (congrArg (fun t => 𝒞.P F (w770926 t)) (funext fun α => aeval_X (R := ℚ) y α)).mpr p)
  rw [w187845] at r
  exact (congrArg (fun t => 𝒞.P K (w770926 t)) (funext fun α => (am _).trans (aeval_X x α))).mp r

theorem elim (w582664 : w800738) (w221971 : w629461) (s N c d : ℕ) : ∃ (q : ℕ) (ψ : Fin q → MvPolynomial (w141595 s N d) ℚ),
    ∀ (F : Type) [Field F] [CharZero F] (O : ValuationSubring F) (y : w141595 s N d → F),
      (w966096 c d O (w770926 y) ↔ (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) := by
  obtain ⟨e⟩ := w221971 s N c d
  refine ⟨e.t, fun l => w080660 (w770926 (X : w141595 s N d → MvPolynomial (w141595 s N d) ℚ)) (e.φ l), fun F _ _ O y => ?_⟩
  obtain ⟨m1, w066881⟩ := (w582664 s N F 0).2.2.2.2.1 d y
  have c1 : (∀ α, (w770926 y).coeff α ∈ O) ↔ ∀ i, y i ∈ O := by
    refine ⟨fun h α => ?_, fun h β => ?_⟩
    · rw [← w066881 α]
      exact h _
    · by_cases m : β ∈ w141595 s N d
      · have e := w066881 ⟨β, m⟩
        rw [show (w770926 y).coeff β = y ⟨β, m⟩ from e]
        exact h _
      · rw [notMem_support_iff.1 fun z => m (m1 z)]
        exact O.zero_mem
  have ev : ∀ l, w080660 (w770926 y) (e.φ l) = aeval y (w080660 (w770926 (X : w141595 s N d → MvPolynomial (w141595 s N d) ℚ)) (e.φ l)) := fun l => by
    obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (w141595 s N d) ℚ →+* F, ∀ P, aeval y P = f P :=
      ⟨(aeval y : MvPolynomial (w141595 s N d) ℚ →ₐ[ℚ] F).toRingHom, fun _ => rfl⟩
    have h := ((w582664 s N _ (w770926 (X : w141595 s N d → MvPolynomial (w141595 s N d) ℚ))).2.2.2.2.2.1 F f).2.2.2.1 (e.φ l)
    have e' : (fun α => f (X α)) = y := funext fun α => (hf _).symm.trans (aeval_X y α)
    rw [w187845, e'] at h
    rw [h, hf]
  rw [e.good F O (w770926 y) m1, c1]
  exact and_congr_right fun _ => exists_congr fun l => by rw [ev]

end w406144
open w406144 w341306.w493630

theorem w687561 : w566127 → w629461 → w101886 → w341306.w562887 → w341306.w144199 → w535222 → w183831 → w207321 := by
  intro w091031 w221971 fb w941228 sh sp st s N n d a b c₀ θ 𝒞 w470490 r
  have w582664 := w091031.w547636
  have one_le : ∀ (F : Type) [Field F] [NumberField F], (1 : ℝ) ≤ |(discr F : ℝ)| := fun F _ _ => by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  obtain ⟨q, ψ, w113447⟩ := elim w582664 w221971 s N (N - (n + 1)) d
  have w514042 : ∀ {F : Type} [Field F] {a : F}, a ≠ 0 → (⊤ : ValuationSubring F).valuation a = 1 := fun h => w654060.2 ⟨h, trivial, trivial⟩
  obtain ⟨c, hc⟩ := st (w141595 s N d) (fun c F _ _ y => Module.finrank ℚ F = r → ∀ M : ℕ, 0 < M → 𝒞.P F (w770926 y) →
    (∀ O : ValuationSubring F, O.valuation (M : F) = 1 → w966096 (N - (n + 1)) d O (w770926 y)) → w987038 c M (w770926 y))
    (fun c c' le F _ _ y h hr M M0 p go => by
      obtain ⟨L, _, _, _, γ, l, z⟩ := h hr M M0 p go
      have t : (1 : ℝ) ≤ M * |(discr F : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) (one_le F)
      exact ⟨L, _, ‹_›, _, γ, l.trans le, fun α => w097175 (mul_le_mul (Nat.cast_le.2 le) (pow_le_pow_right₀ t le)
        (pow_nonneg (zero_le_one.trans t) _) c'.cast_nonneg) (z α)⟩) (by
    intro K _ _ x top
    by_cases w322294 : 𝒞.P K (w770926 x)
    swap
    · obtain ⟨u, u0, h⟩ := v187697 w582664 𝒞 x top w322294
      exact ⟨u, 0, u0, fun F _ _ y k ne _ _ _ p => absurd p (h F y k ne)⟩
    by_cases z : ∃ l, aeval x (ψ l) ≠ 0
    swap
    · refine ⟨1, 0, by simp, fun F _ _ y h _ _ M M0 _ go => ?_⟩
      obtain ⟨l, u⟩ := ((w113447 F ⊤ y).1 (go ⊤ (w514042 (Nat.cast_ne_zero.2 M0.ne')))).2
      exact (z ⟨l, mt (h _) (w654060.1 u).1⟩).elim
    have tt : ∀ O : ValuationSubring K, Over ℚ O → ((∃ T ∈ (fun l => insert (aeval x (ψ l))⁻¹ (Set.range x)) '' {l | aeval x (ψ l) ≠ 0}, T ⊆ O) ↔
        (∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) := fun O o => by
      simp only [Set.exists_mem_image, Set.insert_subset_iff, Set.range_subset_iff, w654060]
      exact ⟨fun ⟨l, a, b, c⟩ => ⟨c, l, a, v509008 o c _, b⟩, fun ⟨c, l, a, _, b⟩ => ⟨l, a, b, c⟩⟩
    obtain ⟨p, m, τ, f, g, ind, w085608, al, fr⟩ := fb s N n d a b c₀ θ 𝒞 w470490 ℚ K (w770926 x) _ w322294 ((Set.toFinite _).image _) fun T u O o v => ⟨w770926 x, 1,
      (w113447 K O x).2 ((tt O o).1 ⟨T, u, v⟩), (w582664 s N _ _).1.symm⟩
    obtain ⟨u₀, w, u0, hw, h1⟩ := w941228 K _ q p m x ψ τ f top z ind w085608 fun O o => by
      simpa only [tt O o] using fr O o
    choose Q hQ using fun α => den (k := ℚ) (al α)
    obtain ⟨u, u1, h2⟩ := sp s N d p K x τ g Q u₀ w top hw hQ
    obtain ⟨a', h1⟩ := h1 r
    obtain ⟨b', h2⟩ := h2 r
    obtain ⟨c, w756057, h3⟩ := v952775 a' one_pos b'
    refine ⟨u * u₀, c, by rw [map_mul]; exact mul_ne_zero u1 u0, fun F _ _ y h ne hr M M0 _ go => ?_⟩
    obtain ⟨H, H1, l1, w079641⟩ := h3 M |(discr F : ℝ)| M0 (one_le F)
    rw [Nat.mul_one] at l1
    obtain ⟨L, _, _, _, g', rk, z'⟩ := h2 F y H hr H1 h ne fun j => w097175 (l1 _ (h1 F y M hr M0 h
      (right_ne_zero_of_mul (map_mul (aeval y) u u₀ ▸ ne)) (fun O v => (w113447 F O y).1 (go O v)) j)) (sh F _).1
    exact ⟨L, _, ‹_›, _, g', rk.trans w756057, fun α => w097175 w079641 (z' α)⟩)
  refine ⟨c, fun K _ _ hr M F M0 p go => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ y : w141595 s N d → K, w770926 y = F := ⟨_, ((w582664 s N K F).2.2.2.1 d (𝒞.basic K F p).1).2.2.2⟩
  exact hc K y hr M M0 p go
end w675311
