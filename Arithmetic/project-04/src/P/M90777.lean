module
public import P.M39924
public import P.M11957
public import P.M68758

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {L : Type} [Field L] [NumberField L]

private theorem w431697 (w : HeightOneSpectrum (𝓞 L)) (n : ℕ) :
    w.valuation L (n : L) ≤ 1 := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

private theorem w858014 {w : HeightOneSpectrum (𝓞 L)} {n : ℕ}
    (hw : w.valuation L (n : L) < 1) : (n : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) n, HeightOneSpectrum.valuation_of_algebraMap] at hw
  exact (w.intValuation_lt_one_iff_mem _).1 hw

theorem w824763 {w : HeightOneSpectrum (𝓞 L)} {l n : ℕ} (hl : l.Prime)
    (hw : w.valuation L (l : L) < 1) (hn : ¬ l ∣ n) : w698702 w (n : L) = 0 := by
  have w815067 := w858014 hw
  have w653346 : (n : 𝓞 L) ∉ w.asIdeal := by
    intro w653346
    obtain ⟨a, b, hab⟩ : IsCoprime (l : ℤ) (n : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hl).2 hn)
    have h1 : (a : 𝓞 L) * (l : 𝓞 L) + (b : 𝓞 L) * (n : 𝓞 L) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 L) hab
    apply w.isPrime.ne_top
    rw [Ideal.eq_top_iff_one, ← h1]
    exact add_mem (Ideal.mul_mem_left _ _ w815067) (Ideal.mul_mem_left _ _ w653346)
  exact w017667.w294002 w w653346 (dvd_pow_self n one_ne_zero)

theorem w726230 {w : HeightOneSpectrum (𝓞 L)} {l : ℕ} (hl : l ≠ 0)
    (hw : w.valuation L (l : L) < 1) :
    0 < w698702 w (l : L) := by
  have h := w017667.w209615 w hl (w858014 hw)
  exact lt_of_lt_of_le one_pos h

private theorem w656985 {w : HeightOneSpectrum (𝓞 L)} {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) (h : w.valuation L (l : L) < 1) (h' : w.valuation L (l' : L) < 1) :
    l = l' := by
  by_contra w713276
  have h0 := w824763 hl h
    (fun hd => w713276 ((Nat.prime_dvd_prime_iff_eq hl hl').1 hd))
  have hpos := w726230 hl'.ne_zero h'
  omega

private theorem w089231 {l : ℕ} (hl : l ≠ 0) :
    ∑ᶠ w : HeightOneSpectrum (𝓞 L), (w698702 w (l : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
      finrank ℚ L * log l := by
  rw [(w145659 L (l : L)).2.1 (Nat.cast_ne_zero.2 hl)]
  simp only [map_natCast, Complex.norm_natCast, Finset.sum_const, Finset.card_univ,
    NumberField.Embeddings.card, nsmul_eq_mul]

theorem w581009 (P : Finset ℕ) (hP : ∀ l ∈ P, l.Prime) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 L))) (r : HeightOneSpectrum (𝓞 L) → ℕ),
      (∀ w ∈ T, r w ∈ P ∧ w.valuation L (r w : L) < 1) ∧
      ∑ w ∈ T, (w698702 w (r w : L) : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank ℚ L * ∑ l ∈ P, log l := by
  have hfin : ∀ l : ℕ, (Function.support fun w : HeightOneSpectrum (𝓞 L) =>
      w698702 w (l : L)).Finite := fun l => (w145659 L (l : L)).1
  set S : ℕ → Finset (HeightOneSpectrum (𝓞 L)) := fun l => (hfin l).toFinset with w677583
  have hS : ∀ l ∈ P, ∀ w, w ∈ S l ↔ w.valuation L (l : L) < 1 := by
    intro l hl w
    have hx : (l : L) ≠ 0 := Nat.cast_ne_zero.2 (hP l hl).ne_zero
    simp only [w677583, Set.Finite.mem_toFinset, Function.mem_support]
    rw [show w698702 w (l : L) = w017667.w698702 w (l : L) from rfl,
      w017667.w631394 w hx]
    exact ⟨fun h => lt_of_le_of_ne (w431697 w l) h, ne_of_lt⟩
  set r : HeightOneSpectrum (𝓞 L) → ℕ :=
    fun w => if h : ∃ l ∈ P, w ∈ S l then h.choose else 0 with w350856
  have hr : ∀ l ∈ P, ∀ w ∈ S l, r w = l := by
    intro l hl w hw
    have h : ∃ l ∈ P, w ∈ S l := ⟨l, hl, hw⟩
    simp only [w350856, h, ↓reduceDIte]
    obtain ⟨w860387, w234599⟩ := h.choose_spec
    exact w656985 (hP _ w860387) (hP l hl) ((hS _ w860387 w).1 w234599) ((hS l hl w).1 hw)
  have hdisj : (P : Set ℕ).PairwiseDisjoint S := by
    intro l hl l' hl' w713276
    rw [Function.onFun, Finset.disjoint_left]
    intro w h1 h2
    exact w713276 ((hr l hl w h1).symm.trans (hr l' hl' w h2))
  refine ⟨P.biUnion S, r, ?_, ?_⟩
  · intro w hw
    obtain ⟨l, hl, hwl⟩ := Finset.mem_biUnion.1 hw
    rw [hr l hl w hwl]
    exact ⟨hl, (hS l hl w).1 hwl⟩
  · rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.sum_congr rfl fun w hw => by rw [hr l hl w hw],
      ← w089231 (L := L) (hP l hl).ne_zero]
    refine (finsum_eq_sum_of_support_subset _ ?_).symm
    intro w hw
    rw [Function.mem_support] at hw
    simp only [Finset.mem_coe, w677583, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    exact hw (by rw [h0]; simp)

theorem w431534 (F : Type) [Field F] [NumberField F] : Finite (F →+* L) :=
  inferInstance

theorem w067269 (F : Type) [Field F] [NumberField F] : Nat.card (F →+* L) ≤ finrank ℚ F := by
  rw [Nat.card_congr (RingHom.equivRatAlgHom F L)]
  have h := cardinalMk_algHom ℚ F L
  rw [Module.finrank_linearMap_self, ← Nat.cast_card] at h
  exact_mod_cast h

end w387988.v622112
