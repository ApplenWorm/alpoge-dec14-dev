import P.M99403
import P.M98716
import P.M35805

set_option autoImplicit false

namespace w341306.w618655
namespace w585442
open NumberField Module

theorem v952775 {σ n k m : ℕ} (hn : n ≤ σ) (hk : 1 ≤ k) (hm : m ≤ n * k) :
    2 * ((6 * m + 13) ^ m * n) ≤ 2 ^ (2 * k) ^ (6 * (σ * σ) + 14 * σ + 1 + 2) := by
  have h1 : (6 * m + 13) ^ m ≤ (2 ^ (6 * m + 13)) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self.le m
  have h2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  have h3 : m ≤ σ * k := hm.trans (Nat.mul_le_mul_right k hn)
  have h4 : k ≤ k * k := Nat.le_mul_of_pos_left k hk
  have h5 : (6 * m + 13) * m + n + 1 ≤ (6 * (σ * σ) + 14 * σ + 1) * (k * k) := by
    have a : m * m ≤ (σ * k) * (σ * k) := Nat.mul_le_mul h3 h3
    have b : σ * k ≤ σ * (k * k) := Nat.mul_le_mul_left σ h4
    have c : σ ≤ σ * k := Nat.le_mul_of_pos_right σ hk
    nlinarith
  have w911673 : ∀ A : ℕ, A * (k * k) ≤ (2 * k) ^ (A + 2) := fun A => by
    rw [pow_add, sq]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) A))
      (Nat.mul_le_mul (by omega) (by omega))
  calc 2 * ((6 * m + 13) ^ m * n) ≤ 2 * ((2 ^ (6 * m + 13)) ^ m * 2 ^ n) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul h1 h2)
    _ = 2 ^ ((6 * m + 13) * m + n + 1) := by
      rw [← pow_mul, ← pow_add]
      exact (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right two_pos (h5.trans (w911673 _))

theorem w987591 (red : w032391) {σ n : ℕ} (hn : n ≤ σ) (K : Type) {L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (g : GL (Fin n) L) : ∃ c : ℕ,
    2 * c ≤ 2 ^ (2 * finrank ℚ K) ^ (6 * (σ * σ) + 14 * σ + 1 + 2) * finrank ℚ L ∧
    ∃ γ : GL (Fin n) K, ∀ (φ : Fin n → K) (j : Fin n),
    ((∀ i, IsIntegral ℤ (∑ l, algebraMap K L (φ l) * g.val l i)) →
      ∃ t : ℤ, Algebra.trace ℚ K (∑ l, φ l * γ.val l j) = t) ∧
    ∀ B : ℝ, (∀ (ι : L →+* ℂ) i, ‖ι (∑ l, algebraMap K L (φ l) * g.val l i)‖ ≤ B) →
      |(Algebra.trace ℚ K (∑ l, φ l * γ.val l j) : ℝ)| ≤ c * B := by
  have := (w478749.w502884 K g).1
  obtain ⟨b, hb⟩ := red _ (w478749.M K g) _ ((w478749.Q K g).comp (w478749.M K g).subtype.toAddMonoidHom) rfl (w478749.w502884 K g).2.2
  obtain ⟨γ, h⟩ := w478749.v757872 K g b hb
  refine ⟨(6 * finrank ℤ (w478749.M K g) + 13) ^ finrank ℤ (w478749.M K g) * (finrank ℚ L * n), ?_, γ,
    fun φ j => ⟨(h φ j).1, fun B k => (h φ j).2.trans ?_⟩⟩
  · have li := ((LinearIndependent.iff_fractionRing ℤ ℚ).1
      (b.linearIndependent.map' (w478749.M K g).subtype (w478749.M K g).ker_subtype)).fintype_card_le_finrank
    have hm : finrank ℤ (w478749.M K g) ≤ n * finrank ℚ K := by
      rw [Fintype.card_fin, finrank_pi_fintype] at li
      simpa using li
    refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right _ (v952775 hn finrank_pos hm))
    simp only [mul_assoc, mul_comm n]
  · have w858269 : 0 ≤ B := (norm_nonneg _).trans (k (Classical.arbitrary _) j)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul (le_of_eq (by push_cast; rfl)) (w478749.up K g φ w858269 k) (norm_nonneg _) (Nat.cast_nonneg _)

theorem v761359 {c P k R : ℕ} (w669257 : 1 ≤ R) (h : 2 * c ≤ 2 ^ (2 * k) ^ P * R) :
    ((2 * c * R * R : ℕ) : ℝ) ≤ w236842 P k 1 * (R : ℝ) ^ 4 := by
  have a : 2 * c * R * R ≤ 2 ^ (2 * k) ^ P * R ^ 4 :=
    calc 2 * c * R * R ≤ 2 ^ (2 * k) ^ P * R * R * R := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)
      _ = 2 ^ (2 * k) ^ P * R ^ 3 := by simp only [mul_assoc, pow_three]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right w669257 (by norm_num))
  rw [w236842, mul_one]
  exact_mod_cast a

end w585442

open NumberField Module w341306.w693945 in
theorem w496001 : w087046 → w899759 → w625984 → w032391 → w187995 → w510727 → w358172 := by
  intro w537204 _ w281353 red w627172 ta
  have ad := fun f g a b => ((w537204 f g).2 a b).1
  have mu := fun f g a b => ((w537204 f g).2 a b).2.1
  refine ⟨fun σ => 6 * (σ * σ) + 14 * σ + 1 + 2, ad _ _ (ad _ _ (ad _ _ (mu _ _ (.const 6) (mu _ _ .id .id))
    (mu _ _ (.const 14) .id)) (.const 1)) (.const 2), fun σ n hn K L _ _ _ _ _ w670872 g b N B w277002 w314287 co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨c, hc, γ, hγ⟩ := w585442.w987591 red hn K g
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [w932147, w707494, Algebra.trace_trace] at k
  have w287158 : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j,
      (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := w405995 fun m => (w281353.1 L N (g.val l m) w314287).1 fun O o => (hO O o l m).1
    have a := w042574 (algebraMap K L) (w627172 K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [w979631 (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (w042574 _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans
        (w979631 (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (w281353.1 L N _ w314287).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := w443571 (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b))
    (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos w314287).ne')
      (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 w277002.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L),
    mul_assoc (discr K : L)]
  refine ⟨(w627172 L _ fun z hz => ?_).2 N w670872 fun O o => ?_,
    fun e => (size (c := c) (B := B) e _ le_rfl (ta L _ _ (fun z A hz => ?_) e)).trans ?_⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun s _ => w042574 (s : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (w526726 _)).mul (co s.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (w287158 O o l j)
  · exact ((k z i j).2 _ fun e m => v447657 le_rfl hz (fun s => (co s.symm i m).2) e).trans_eq (by ring)
  · have w858269 : 0 ≤ B := (norm_nonneg _).trans ((co 1 i j).2 e)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (w585442.v761359 finrank_pos hc) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (abs_nonneg _)) w858269

end w341306.w618655
