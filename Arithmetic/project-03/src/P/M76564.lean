module

public import P.M01166

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

variable {ι : Type} [DecidableEq ι]

private theorem w661928 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : ι × ι × ι × ι → R) (T : Finset ι) (i j l : ι) :
    (w379305 r T i j l).map f = w379305 (f ∘ r) T i j l := by
  unfold w379305
  split_ifs <;> simp

private theorem w283622 {k : Type} [Field k] {a : ι → k} {T : Finset ι}
    {i j l l' : ι} (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) (hl : l ≠ l') :
    (w379305 (w252216 a) T i j l').eval (w252216 a (l, i, j, i)) *
      (if l' ∈ T then w252216 a (j, i, l, l') else w252216 a (l', i, l', l)) = 1 := by
  have hji : a j - a i ≠ 0 := sub_ne_zero.2 (ha.ne hij.symm)
  have hll : a l - a l' ≠ 0 := sub_ne_zero.2 (ha.ne hl)
  unfold w379305
  split_ifs with h
  · simp only [eval_sub, eval_X, eval_C, w252216]
    field_simp
    ring
  · have hli : a l' - a i ≠ 0 := sub_ne_zero.2 (ha.ne fun e => h (by rwa [e]))
    have hll' : a l' - a l ≠ 0 := sub_ne_zero.2 (ha.ne hl.symm)
    simp only [eval_sub, eval_one, eval_mul, eval_X, eval_C, w252216]
    field_simp
    ring

private theorem w738645 {k K : Type} [Field k] [Field K] [Algebra k K] {a : ι → k}
    {T : Finset ι} {i j l : ι} (t : K) (ha : Function.Injective a) (hij : i ≠ j) (hi : i ∈ T) :
    aeval ((t - algebraMap k K (a i)) / algebraMap k K (a j - a i))
        (w379305 (w252216 a) T i j l) =
      if l ∈ T then (t - algebraMap k K (a l)) / algebraMap k K (a j - a i)
      else (algebraMap k K (a l) - t) / algebraMap k K (a l - a i) := by
  have hinj := (algebraMap k K).injective
  have hji : algebraMap k K (a j) - algebraMap k K (a i) ≠ 0 :=
    sub_ne_zero.2 (hinj.ne (ha.ne hij.symm))
  unfold w379305
  split_ifs with h
  · simp only [map_sub, aeval_X, aeval_C, w252216, map_div₀]
    field_simp
    ring
  · have hli : algebraMap k K (a l) - algebraMap k K (a i) ≠ 0 :=
      sub_ne_zero.2 (hinj.ne (ha.ne fun e => h (by rwa [e])))
    simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, w252216, map_div₀]
    field_simp
    ring

private theorem w617542 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : w237025 k A) {c₀ c₁ : A} (h₀ : c₀ ∈ F.level 2) (h₁ : c₁ ∈ F.level 1) :
    C c₀ + C c₁ * X ∈ w331577 F 2 := by
  refine fun m => ⟨fun hm => ?_, fun hm => ?_⟩
  · interval_cases m
    · simpa [coeff_C, coeff_C_mul_X] using h₀
    · simpa [coeff_C, coeff_C_mul_X] using h₁
    · simp
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
    simp

private theorem w759525 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : w237025 k A) {r : ι × ι × ι × ι → A} {T : Finset ι} {i j l : ι}
    (w660186 : l ∈ T → r (l, i, j, i) ∈ F.level 1) (hout : l ∉ T → r (j, i, l, i) ∈ F.level 1) :
    w379305 r T i j l ∈ w331577 F 2 := by
  have one_mem (n : ℕ) : (1 : A) ∈ F.level n := F.mono (Nat.zero_le n) F.one_mem
  unfold w379305
  split_ifs with h
  · convert w617542 F (F.mono (by norm_num) (neg_mem (w660186 h))) (one_mem 1)
      using 1
    simp [sub_eq_neg_add]
  · convert w617542 F (one_mem 2) (neg_mem (hout h)) using 1
    simp [sub_eq_add_neg]

theorem w786154 : w080175 :=
  fun _ _ _ => ⟨fun _ _ _ _ => w661928, fun _ _ _ _ _ _ _ _ ha hij hi hl =>
    w283622 ha hij hi hl, fun _ _ _ _ _ _ _ _ _ _ t ha hij hi =>
    w738645 t ha hij hi, fun _ _ _ _ _ F _ _ _ _ _ w660186 hout =>
    w759525 F w660186 hout⟩

end w439130.w250134.v370472
