import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w265180

open w439130.w469703

theorem w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w875373, ← WithZero.coe_mul, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
  ring

theorem w650837 {x : Γ} (hx : x ≠ 0) (n : ℕ) : w875373 (x ^ n) = n * w875373 x := by
  induction n with
  | zero => simp [w875373]; rfl
  | succ n ih =>
    rw [pow_succ, w295601 (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem w345801 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (w246520 : w553964 x = 0) (w331628 : w553964 y = 0)
    (h : x ≤ y) : w875373 y ≤ w875373 x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [w553964, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at w246520 w331628
  simp only [w875373, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · linarith
  · linarith [h.2]

theorem w041479 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    f (w016495 u) = w016495 (f ∘ u) := by
  simp [w016495, w324735, map_ofNat]

end w265180

theorem w265180 : w001466 := by
  intro w764786 w382930 L _ _ N a hN hC hg hM hP
  obtain ⟨hsum, w713276, hoff⟩ := hP
  have ha : ∀ i, a i ≠ 0 := fun i h => w713276 i (by simp [h]; omega)
  have key := w764786 L (fun i => a i ^ N) hC hg hsum w713276 hoff ?_ ?_
  · obtain ⟨j, hj⟩ := w382930 _ _ key
    refine ⟨j, ?_⟩
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_zero, w265180.w041479]
    exact hj
  · obtain ⟨i, j, h⟩ := hM
    exact ⟨i, j, by rw [← div_pow]; exact h.pow (by omega)⟩
  · intro v w573381 _ i
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (a i ^ N))
    have hle : v (a i ^ N) ≤ v (a m ^ N) := hm ▸ Finset.le_sup (f := fun i => v (a i ^ N))
      (Finset.mem_univ i)
    have w961853 : ∀ k, v (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).mpr (ha k)
    have h1 := w265180.w345801 (by rw [map_pow]; exact pow_ne_zero _ (w961853 i))
      (by rw [map_pow]; exact pow_ne_zero _ (w961853 m)) (w573381.1 _) (w573381.1 _) hle
    rw [map_pow, map_pow, w265180.w650837 (w961853 i), w265180.w650837 (w961853 m)] at h1
    have he : v121985 v (fun i => a i ^ N) i =
        N * (w469703.w875373 (v (a i)) - w469703.w875373 (v (a m))) := by
      show w469703.w875373 (v (a i ^ N)) - w469703.w875373 (Finset.univ.sup fun k => v (a k ^ N)) = _
      rw [hm, map_pow, map_pow, w265180.w650837 (w961853 i), w265180.w650837 (w961853 m)]
      ring
    have hN' : (7 : ℤ) ≤ N := by exact_mod_cast hN
    have hd : 0 ≤ w469703.w875373 (v (a i)) - w469703.w875373 (v (a m)) := by nlinarith
    show v121985 v (fun i => a i ^ N) i = 0 ∨ 7 ≤ v121985 v (fun i => a i ^ N) i
    rw [he]
    rcases hd.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; nlinarith

end w439130.w242815
