import P.M12990

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {R R' : Type} [CommRing R] [CommRing R']

theorem v570845 (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem w509540 (c : R) (y : R⸨X⸩) : algebraMap R R⸨X⸩ c * y = c • y := by
  rw [v570845, HahnSeries.C_mul_eq_smul]

theorem w442611 (c : R) (y z : R⸨X⸩) : (c • y) * z = c • (y * z) := by
  rw [← w509540, ← w509540, mul_assoc]

theorem w192255 (c : R) (y z : R⸨X⸩) : y * (c • z) = c • (y * z) := by
  rw [← w509540, ← w509540, mul_left_comm]

theorem v419449 {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : ((c • y : A) : R⸨X⸩) = c • (y : R⸨X⸩) := by
  rw [Algebra.smul_def, Subalgebra.coe_mul, ← w509540]
  rfl

theorem v944768 {A : Subalgebra R R⸨X⸩} (c : R) {y : R⸨X⸩} (hy : y ∈ A) : c • y ∈ A :=
  w509540 c y ▸ A.mul_mem (A.algebraMap_mem c) hy

theorem w219833 {A : Subalgebra R R⸨X⸩} (φ : A) (q : R[X]) : ((aeval φ q : A) : R⸨X⸩) = aeval φ.1 q :=
  (aeval_algHom_apply A.val φ q).symm

def w687290 (A : Subalgebra R R⸨X⸩) : A →ₗ[R] R⸨X⸩ where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' := v419449

theorem w159441 (φ : R⸨X⸩) {q : R[X]} {n : ℕ} (hn : q.natDegree < n) :
    aeval φ q = ∑ e ∈ Finset.range n, q.coeff e • φ ^ e := by
  rw [aeval_def, eval₂_eq_sum_range' _ hn]
  exact Finset.sum_congr rfl fun e _ => w509540 _ _

theorem w808340 {A : Subalgebra R R⸨X⸩} {k : ℕ} (c : v167553 k → R) (φ f : A) : ((v294300 c φ f : A) : R⸨X⸩) =
    f.1 ^ k - φ.1 ^ (k + 1) + ∑ p : v167553 k, c p • (φ.1 ^ (p.1.1 : ℕ) * f.1 ^ (p.1.2 : ℕ)) := by
  simp only [v294300, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    v419449, Subalgebra.coe_mul]

def w523920 (m : ℤ) (y : R⸨X⸩) : Prop := ∀ n < -m, y.coeff n = 0

namespace w523920
variable {m m' : ℤ} {y z : R⸨X⸩}

theorem v665726 : w523920 m (0 : R⸨X⸩) := fun _ _ => rfl

theorem mono (h : w523920 m y) (hm : m ≤ m') : w523920 m' y := fun n hn => h n (by omega)

theorem add (hy : w523920 m y) (hz : w523920 m z) : w523920 m (y + z) := fun n hn => by
  rw [HahnSeries.coeff_add, hy n hn, hz n hn, add_zero]

theorem v121055 (hy : w523920 m y) (hz : w523920 m z) : w523920 m (y - z) := fun n hn => by
  rw [HahnSeries.coeff_sub, hy n hn, hz n hn, sub_zero]

theorem smul (c : R) (hy : w523920 m y) : w523920 m (c • y) := fun n hn => by
  rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

theorem v078602 {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} (h : ∀ i ∈ s, w523920 m (v i)) : w523920 m (∑ i ∈ s, v i) :=
  Finset.sum_induction v (w523920 m) (fun _ _ => add) v665726 h

theorem mul (hy : w523920 m y) (hz : w523920 m' z) : w523920 (m + m') (y * z) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  by_cases h : p.1 < -m
  · exact absurd (hy _ h) h1
  · exact absurd (hz _ (by omega)) h2

theorem v542387 (hy : w523920 m y) (hz : w523920 m' z) :
    (y * z).coeff (-(m + m')) = y.coeff (-m) * z.coeff (-m') := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (-m, -m') (fun p hp w713276 => ?_) fun h => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < -m
    · exact absurd (hy _ h) h1
    · by_cases h' : p.2 < -m'
      · exact absurd (hz _ h') h2
      · exact absurd (Prod.ext (by omega) (by omega)) w713276
  · by_contra w713276
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul w713276, right_ne_zero_of_mul w713276, by simp only; omega⟩)

theorem v771214 (hy : w523920 m y) (h : y.coeff (-m) = 0) : w523920 (m - 1) y := fun n hn => by
  rcases eq_or_ne n (-m) with rfl | w713276
  · exact h
  · exact hy n (by omega)

theorem map (ρ : R →+* R') (hy : w523920 m y) : w523920 m (y.map ρ) := fun n hn => by
  rw [HahnSeries.map_coeff, hy n hn, map_zero]

end w523920

theorem w093052 (y : R⸨X⸩) : w523920 (-y.order) y := fun _ hn =>
  HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hn)

theorem w529827 (y : R⸨X⸩) : ∃ m : ℕ, w523920 m y :=
  ⟨(-y.order).toNat, (w093052 y).mono (Int.self_le_toNat _)⟩

theorem w175564 {m : ℤ} {y : R⸨X⸩} (hy : y ≠ 0) : w523920 m y ↔ -m ≤ y.order :=
  (HahnSeries.le_order_iff_forall hy).symm

theorem w288743 {m : ℤ} {y : R⸨X⸩} (hy : w523920 m y) (h : y.coeff (-m) ≠ 0) : y.order = -m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((w175564 (HahnSeries.ne_zero_of_coeff_ne_zero h)).1 hy)

end w439130.w705092.w742786

namespace w439130.w705092.w541206.w371391
open w742786

variable {R R' : Type} [CommRing R] [CommRing R'] {k l : ℕ} {y z : R⸨X⸩}

theorem w552923 (h : w371391 k y) : w523920 k y := h.2

theorem v122109 : w371391 0 (1 : R⸨X⸩) :=
  ⟨by simp, fun n hn => by rw [HahnSeries.coeff_one, ite_eq_right (by simpa using hn.ne)]⟩

theorem mul (hy : w371391 k y) (hz : w371391 l z) : w371391 (k + l) (y * z) :=
  ⟨by rw [Nat.cast_add, hy.w552923.v542387 hz.w552923, hy.1, hz.1, mul_one],
    by rw [Nat.cast_add]; exact hy.w552923.mul hz.w552923⟩

theorem pow (hy : w371391 k y) (n : ℕ) : w371391 (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using v122109
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hy

theorem map (ρ : R →+* R') (hy : w371391 k y) : w371391 k (y.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hy.1, map_one], hy.w552923.map ρ⟩

theorem w011910 (hy : w371391 k y) (hz : w523920 (k - 1) z) : w371391 k (y + z) :=
  ⟨by rw [HahnSeries.coeff_add, hy.1, hz _ (by omega), add_zero], hy.w552923.add (hz.mono (by omega))⟩

theorem v915263 [Nontrivial R] (hy : w371391 k y) : y ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)

theorem v490586 [Nontrivial R] (hy : w371391 k y) : y.order = -k :=
  w288743 hy.w552923 (by rw [hy.1]; exact one_ne_zero)

theorem w283871 (hy : w371391 k y) (hz : w523920 k z) : w523920 (k - 1) (z - z.coeff (-k) • y) :=
  (hz.v121055 (hy.w552923.smul _)).v771214 (by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hy.1, smul_eq_mul, mul_one, sub_self])

end w439130.w705092.w541206.w371391

namespace w439130.w705092.w742786
open w541206

variable {R R' : Type} [CommRing R] [CommRing R']

def v878620 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite ρ]
  map_add' y z := by ext; simp
  map_mul' y z := HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem v435909 (ρ : R →+* R') (y : R⸨X⸩) : v878620 ρ y = y.map ρ := rfl

theorem w244130 (ρ : R →+* R') (c : R) (y : R⸨X⸩) : v878620 ρ (c • y) = ρ c • v878620 ρ y := by
  ext; simp [v435909]

theorem w329398 (ρ : R →+* R') (c : R) :
    v878620 ρ (algebraMap R R⸨X⸩ c) = algebraMap R' R'⸨X⸩ (ρ c) := by
  rw [← mul_one (algebraMap R _ c), w509540, w244130, map_one, ← w509540, mul_one]

theorem w685284 (ρ : R →+* R') (φ : R⸨X⸩) (q : R[X]) :
    v878620 ρ (aeval φ q) = aeval (v878620 ρ φ) (q.map ρ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext1 c
  exact w329398 ρ c

section Echelon
variable {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} {w : ι → ℕ} {c : ι → R} {m : ℤ}

theorem w597211 (w573381 : ∀ i ∈ s, w371391 (w i) (v i)) (hc : ∀ i ∈ s, m < w i → c i = 0) :
    w523920 m (∑ i ∈ s, c i • v i) := w523920.v078602 fun i hi => by
  by_cases h : m < w i
  · rw [hc i hi h, zero_smul]; exact w523920.v665726
  · exact ((w573381 i hi).w552923.mono (not_lt.1 h)).smul _

theorem w120104 (hw : InjOn w s) (w573381 : ∀ i ∈ s, w371391 (w i) (v i)) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, w i < w j → c j = 0) : (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [HahnSeries.coeff_smul, (w573381 i hi).1, smul_eq_mul, mul_one]
  · intro j hj w713276
    rw [HahnSeries.coeff_smul]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [hc j hj h, zero_smul]
    · exact absurd (hw hi hj h).symm w713276
    · rw [(w573381 j hj).2 _ (by omega), smul_zero]

theorem w406282 (hw : InjOn w s) (w573381 : ∀ i ∈ s, w371391 (w i) (v i))
    (h : ∀ i ∈ s, m < w i → (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0) : ∀ i ∈ s, m < w i → c i = 0 := by
  classical
  by_contra w713276
  push Not at w713276
  obtain ⟨i, hi, hmax⟩ := (s.filter fun i => m < w i ∧ c i ≠ 0).exists_max_image w
    (let ⟨i, h1, h2⟩ := w713276; ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hi, hm, hc⟩ := Finset.mem_filter.1 hi
  refine hc ((w120104 hw w573381 hi fun j hj hlt => ?_).symm.trans (h i hi hm))
  by_contra hj'
  exact absurd (hmax j (Finset.mem_filter.2 ⟨hj, by omega, hj'⟩)) (not_le.2 hlt)

theorem w469140 (hw : InjOn w s) (w573381 : ∀ i ∈ s, w371391 (w i) (v i))
    (h : w523920 m (∑ j ∈ s, c j • v j)) : ∀ i ∈ s, m < w i → c i = 0 :=
  w406282 hw w573381 fun _ _ hm => h _ (by omega)

theorem w831891 (hw : InjOn w s) (w573381 : ∀ i ∈ s, w371391 (w i) (v i))
    (h : ∑ j ∈ s, c j • v j = 0) : ∀ i ∈ s, c i = 0 := fun i hi =>
  w469140 (m := -1) hw w573381 (h ▸ w523920.v665726) i hi (by omega)

theorem w387862 (hw : InjOn w s) (w573381 : ∀ i ∈ s, w371391 (w i) (v i)) (z : R⸨X⸩) :
    ∃ c : ι → R, ∀ i ∈ s, (z + ∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on_max_value w generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha hmax ih =>
    have hva := w573381 a (Finset.mem_insert_self a s)
    have hvs : ∀ i ∈ s, w371391 (w i) (v i) := fun i hi => w573381 i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := ih (hw.mono (by simp)) hvs (z + (-z.coeff (-(w a : ℤ))) • v a)
    refine ⟨Function.update c a (-z.coeff (-(w a : ℤ))), fun i hi => ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hlt : ∀ j ∈ s, (w i : ℤ) - 1 < w j → c j = 0 := fun j hj h => absurd
        (hw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) (by have := hmax j hj; omega))
        (ne_of_mem_of_not_mem hj ha)
      rw [HahnSeries.coeff_add, w597211 hvs hlt _ (by omega), HahnSeries.coeff_add, HahnSeries.coeff_smul,
        hva.1, smul_eq_mul, mul_one, add_neg_cancel, add_zero]
    · exact hc i hi

end Echelon

theorem w714236 {d : ℕ} (b : Fin d → ℂ) : (v730958 b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem w736458 {d : ℕ} (b : Fin d → ℂ) : (v730958 b).natDegree = d := by
  rw [v730958, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt b

theorem w572725 {d : ℕ} (b : Fin d → ℂ) (i : Fin d) : (v730958 b).coeff i = b i := by
  rw [v730958, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hj (Fin.ext h).symm]
  · simp

theorem w796373 {d : ℕ} {D : ℂ[X]} (hD : D.Monic) (hd : D.natDegree = d) :
    v730958 (fun i : Fin d => D.coeff i) = D := by
  subst hd
  conv_rhs => rw [hD.as_sum]
  rw [v730958, Finset.sum_range fun i => C (D.coeff i) * X ^ i]

theorem w268233 {d : ℕ} : Function.Injective (v730958 : (Fin d → ℂ) → ℂ[X]) := fun b b' h =>
  funext fun i => by rw [← w572725 b, h, w572725]

section Gaps
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ γ' : ℕ}

theorem w060579.v633342 (h : w060579 A γ) (h' : w060579 A γ') : γ = γ' :=
  Nat.cast_injective (h.2.symm.trans h'.2)

theorem w060579.v500185 (h : w060579 A γ) {y : ℂ⸨X⸩} (hy : y ∈ A) (h0 : w523920 (-1) y) : y = 0 := by
  by_contra w713276
  have h1 := (w175564 w713276).1 h0
  have h2 := h.1 y hy
  omega

theorem w549443 {j : ℕ} : (∀ y ∈ A, y.order ≠ -j) ↔ ¬∃ y ∈ A, w371391 j y := by
  refine ⟨fun h ⟨y, hy, hm⟩ => h y hy hm.v490586, fun h y hy e => h ?_⟩
  rcases eq_or_ne y 0 with rfl | w713276
  · obtain rfl : j = 0 := by simpa using e.symm
    exact ⟨1, A.one_mem, w371391.v122109⟩
  · have hc : y.coeff (-j) ≠ 0 := fun e' => w713276 (HahnSeries.coeff_order_eq_zero.1 (e ▸ e'))
    refine ⟨(y.coeff (-j))⁻¹ • y, v944768 _ hy, ?_, w523920.smul _ ((w175564 w713276).2 e.ge)⟩
    rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]

theorem w801214 (x : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) : x (aeval φ q) = q.eval (x φ) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

end Gaps

end w439130.w705092.w742786
