import P.M94263

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module WithZero w849852
open scoped Classical LaurentSeries

theorem w013134 (h : w669073) : w692647.v137734 := by
  intro K L _ _ _ _ _ _ x u J w513829 d C hd hC k a ha
  obtain ⟨e1, e2⟩ := h.w594559 K L x u
  have hu := e1.2 ⟨J, w513829⟩
  have e := fun z => (e2 J w513829 z).1
  let T : w169090 (k • v749107 x) →ₗ[K] (Fin k → K) := .pi fun i => v325187 J 1 _ (-i - 1)
  let S : w169090 C →ₗ[K] Dual K (Fin k → K) := ∑ i : Fin k, (v325187 J (d u) C i).smulRight (.proj i)
  have hT : ∀ z i, T z i = (J z).coeff (-i - 1) := fun z i => by simp [T, w431219]
  have hS : ∀ φ b, S φ b = ∑ i, b i * (J (φ / d u)).coeff i := fun φ b => by
    simp [S, w431219, LinearMap.sum_apply, mul_comm]
  have p1 : ∀ z : w169090 (k • v749107 x), ∀ l < -(k : ℤ), (J z).coeff l = 0 := fun z => (e z k).1 (by simpa using z.2 x)
  have p2 : ∀ φ : w169090 C, ∀ l < 0, (J (φ / d u)).coeff l = 0 := fun φ => by
    simpa using (e _ 0).1 ((w000174 hd hC hu φ 0).2 (by simpa using φ.2 x))
  have w456038 : finrank K T.ker ≤ v750528 (0 : w385141 K L) := v259755 _ fun z hz P => by
    rcases eq_or_ne P x with rfl | ne
    · refine (e z 0).2 fun l hl => ?_
      rcases lt_or_ge l (-k) with t | t
      · exact p1 z l t
      · have := (hT z ⟨(-l - 1).toNat, by omega⟩).symm.trans (congrFun hz _)
        rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin k) : ℕ) : ℤ) - 1 = l by simp only; omega] at this
    · simpa [ne] using w459524.1 z.2 P
  have w475049 : finrank K S.ker ≤ v750528 (C - k • v749107 x) := v259755 _ fun φ hφ => w459524.2 fun P => by
    rcases eq_or_ne P x with rfl | ne
    · have : P.1 φ ≤ exp (C P + -k) := (w000174 hd hC hu φ _).1 <| (e _ _).2 fun l hl => by
        rcases lt_or_ge l 0 with t | t
        · exact p2 φ l t
        · have := (hS φ (Pi.single ⟨l.toNat, by omega⟩ 1)).symm.trans (LinearMap.congr_fun hφ _)
          rw [Finset.sum_eq_single ⟨l.toNat, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)] at this
          simpa [max_eq_left t] using this
      simpa [sub_eq_add_neg] using this
    · simpa [ne] using w459524.1 φ.2 P
  have c := hC.v599583 hd
  obtain ⟨z, hz⟩ := v688444 T S (fun z φ => by
    have := h.w445840 K L x u J w513829 d C hd hC (z * φ) fun P ne => by
      simpa [ne] using w459524.1 (w491780 z.2 φ.2) P
    rw [mul_div_assoc, map_mul, v542387 k _ _ (p1 z) (p2 φ)] at this
    simpa only [hS, hT] using this) (v := a) (by
      have c1 := c (k • v749107 x)
      have c2 := c.v957260.2
      have w915672 : (k • v749107 x).degree = k := by simp
      rw [w629958] at w456038
      rw [finrank_fin_fun]
      change _ ≤ v750528 (k • v749107 x) + v750528 C
      omega) fun φ => (hS φ a).trans (ha φ φ.2)
  exact ⟨z, z.2, fun i => (hT z i).symm.trans (congrFun hz i)⟩

end w439130.v240138.w692647
