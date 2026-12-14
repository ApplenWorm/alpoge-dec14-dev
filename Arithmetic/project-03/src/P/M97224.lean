module
public import P.M53251

@[expose] public section

namespace w439130.v447140.w851393

private theorem w682341 {R : Type} [CommRing R] (A B : R) (ν m i : ℕ) (h : ν ≤ m + i) :
    A ^ m * B ^ i ∈ Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) := by
  rcases le_or_gt i ν with hi | hi
  · have hmem : A ^ (ν - i) * B ^ i ∈
        Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) :=
      Ideal.subset_span ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, m = (ν - i) + d := ⟨m - (ν - i), by omega⟩
    have heq : A ^ m * B ^ i = A ^ (ν - i) * B ^ i * A ^ d := by rw [hd, pow_add]; ring
    rw [heq]
    exact Ideal.mul_mem_right _ _ hmem
  · have hmem : A ^ (ν - ν) * B ^ ν ∈
        Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) :=
      Ideal.subset_span ⟨⟨ν, Nat.lt_succ_self ν⟩, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d, i = ν + d := ⟨i - ν, by omega⟩
    have heq : A ^ m * B ^ i = A ^ (ν - ν) * B ^ ν * (A ^ m * B ^ d) := by
      rw [hd, Nat.sub_self, pow_add]; ring
    rw [heq]
    exact Ideal.mul_mem_right _ _ hmem

theorem w154686 : w326355 := by
  intro R _ A B β γ ν T e
  have hmem : ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j ∈
      Ideal.span (Set.range fun k : Fin (ν + 1) => A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) := by
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [add_pow, Finset.mul_sum]
    refine Ideal.sum_mem _ fun i hi => ?_
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have key := w682341 A B ν ((ν - j) + (j - i)) i (by omega)
    have w362322 := Ideal.mul_mem_right (e j * β ^ i * γ ^ (j - i) * (j.choose i : R)) _ key
    convert w362322 using 1
    rw [pow_add]
    ring
  obtain ⟨c, hc⟩ : ∃ c : Fin (ν + 1) → R,
      ∑ k, c k * (A ^ (ν - (k : ℕ)) * B ^ (k : ℕ)) =
        ∑ j ∈ Finset.range (T + 1), A ^ (ν - j) * e j * (β * B + γ * A) ^ j := by
    first
      | exact Ideal.mem_span_range_iff_exists_fun.mp hmem
      | simpa [smul_eq_mul] using (Submodule.mem_span_range_iff_exists_fun (R := R)).mp hmem
  refine ⟨fun j => if h : j < ν + 1 then c ⟨j, h⟩ else 0, ?_⟩
  rw [← hc, Finset.sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dif_pos k.isLt, Fin.eta]
  ring

end w439130.v447140.w851393
