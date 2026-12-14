import P.M94263

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module WithZero w849852
open scoped Classical LaurentSeries

namespace w146397
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L] {W : ValuationSubring K}
  {f : L} {m : ℕ} {Q : Fin m → v921748 K L}

theorem w229239 (h : w268013) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : w984841 W f Q) (ht : ν.w021741) (i : Fin m)
    {J : L →ₐ[K] K⸨X⸩} (w513829 : w011663 (Q i) (w243281 (Q i) f) J) {d : Derivation K L L} {C : w385141 K L} (hd : d ≠ 0)
    (hC : w714403 d C) {n : ℕ} (hn : 2 * w236986 K L ≤ n + 1) {φ : L} (hφ : φ ∈ w169090 C) (h0 : φ ≠ 0) : ∃ j : Fin n, ∀ l,
      W.valuation ((J (φ / d f)).coeff l) ≤ W.valuation ((J (φ / d f)).coeff j) := by
  obtain ⟨-, -, w042049, w182631, -⟩ := h.w223723 K L W hW f m Q ν ht i
  have w085608 := w823926 hd ν.tr
  obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 (ν.w538610 i).1).2.1 (φ / d f)
  have a0 : a ≠ 0 := by rintro rfl; simp [h0, w085608] at ha
  obtain ⟨z, hz⟩ : ∃ z, φ / d f = a • z := ⟨a⁻¹ • (φ / d f), by rw [smul_inv_smul₀ a0]⟩
  have w617143 : (ν.w538610 i).1.V.valuation z = 1 := by
    rwa [hz, Algebra.smul_def, map_mul, mul_eq_left₀ (by simpa using a0)] at ha
  have w595411 : z ∈ w169090 (C + w269440 K (d f)) := by
    rw [← Submodule.smul_mem_iff _ a0, ← hz, div_eq_mul_inv]
    refine w491780 hφ ((w756711 (inv_ne_zero w085608)).2 ?_)
    rw [← w837436 (inv_ne_zero w085608) w085608, inv_mul_cancel₀ w085608, w823434.2 ⟨1, map_one _⟩]
  have w109557 : ∀ P, w889499 ν i P → (C + w269440 K (d f)) P = 0 := fun P hP => by
    have := (w985506 hd P (w182631 P hP).1).2
    rw [map_sub, d.map_algebraMap, sub_zero] at this
    rw [Finsupp.add_apply, hC P, w042603, v921748.v121985, v921748.v121985, this, neg_add_cancel]
  have c := h.w573956 K L W hW f m Q ν ht i _ z w595411 w617143 w109557
  rw [map_add, w559978, (hC.v599583 hd).v957260.1] at c
  have r : ∀ P, w889499 ν i P → P.1 z ≤ exp 0 := fun P hP => w109557 P hP ▸ w459524.1 w595411 P
  obtain ⟨c1, c2⟩ := h.w913698 K L W hW f m Q ν ht i J w513829 z
    ((w042049 z).2 ⟨((ν.w538610 i).1.V.valuation_le_one_iff z).1 w617143.le, r⟩)
  have : ¬ ∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1 := by
    rw [c2, v921748.w719894 _ ((ν.w538610 i).1.w341591.2 w617143), exp_le_exp]
    omega
  push Not at this
  obtain ⟨j, w630743, w367541⟩ := this
  have w271445 : 0 ≤ j := by
    by_contra t
    rw [(((h.w594559 K L _ _).2 J w513829 z).1 0).1 (r _ (ν.centre i).symm) j (by omega)] at w367541
    simp at w367541
  refine ⟨⟨j.toNat, by omega⟩, fun l => ?_⟩
  rw [hz, v305383, v305383, map_mul, map_mul, Int.toNat_of_nonneg w271445]
  exact mul_le_mul_right (((W.valuation_le_one_iff _).2 (c1 l)).trans w367541) _

end w146397

theorem w718495 (h : w268013) : w692647.v383891 := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J w513829 k hk
  rcases k with _ | n
  · refine ⟨1, w459524.2 fun P => by simp, by simp, fun l _ => ?_⟩
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    exacts [W.one_mem, W.zero_mem]
  obtain ⟨t, t1, t2⟩ := w034299 (k := K) (F := L)
  obtain ⟨d, d1⟩ := w917704 t1
  have hd : d ≠ 0 := by rintro rfl; simp at d1
  obtain ⟨C, hC⟩ := w636393 hd
  obtain ⟨a, a1, a2⟩ := h.w961297 K (w169090 C) W n (v325187 J (d f) C n) (fun j => v325187 J (d f) C j) fun φ => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact .inl (map_zero _)
    · exact .inr ((w146397.w229239 h hW ν ht i w513829 hd hC hk φ.2 (by simpa using h0)).imp fun _ t => t n)
  obtain ⟨z, w617143, w020316⟩ := h.w073270 K L _ _ J w513829 d C hd hC (n + 1) (Fin.snoc (fun j => -a j) 1) fun φ hφ => by
    have := LinearMap.congr_fun a2 ⟨φ, hφ⟩
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, w431219, smul_eq_mul] at this
    rw [map_sub, d.map_algebraMap, sub_zero, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, one_mul, this, neg_mul,
      Finset.sum_neg_distrib, neg_add_cancel]
  have w209388 : ∀ j : Fin (n + 1), (J z).coeff (-j - 1) ∈ W := fun j => by
    rw [w020316]
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact W.one_mem
    | cast j => rw [Fin.snoc_castSucc]; exact neg_mem (a1 j)
  refine ⟨z - algebraMap K L ((J z).coeff 0), sub_mem w617143 (w459524.2 fun P => (w425345 P _).trans ?_), ?_,
    fun l hl => ?_⟩
  · rw [← exp_zero, exp_le_exp]
    exact (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) (n + 1) : (0 : w385141 K L) ≤ _) P
  · have := w020316 (Fin.last n)
    rw [Fin.snoc_last, Fin.val_last] at this
    rw [map_sub, w500998, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, ← this]
    congr 1
    omega
  · rw [map_sub, w500998, HahnSeries.coeff_sub]
    rcases hl.eq_or_lt with rfl | hl
    · simp
    rw [HahnSeries.coeff_single_of_ne hl.ne, sub_zero]
    rcases lt_or_ge l (-(n + 1 : ℕ)) with t | t
    · rw [(((h.w594559 K L _ _).2 J w513829 z).1 _).1 (by simpa using w459524.1 w617143 (Q i)) l t]
      exact W.zero_mem
    · have := w209388 ⟨(-l - 1).toNat, by omega⟩
      rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin (n + 1)) : ℕ) : ℤ) - 1 = l by simp only; omega] at this

end w439130.v240138.w692647
