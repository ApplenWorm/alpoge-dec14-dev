module
public import P.M19866

public section

namespace w439130.w611278.w141474

private def w718590 (A L : Type) [CommRing A] [Field L] [Algebra A L] (z : L) :
    Ideal A :=
  Submodule.comap (LinearMap.toSpanSingleton A L z) (LinearMap.range (Algebra.linearMap A L))

private theorem w396042 {A L : Type} [CommRing A] [Field L] [Algebra A L] {z : L}
    {r : A} : r ∈ w718590 A L z ↔ ∃ w, algebraMap A L r * z = algebraMap A L w := by
  simp [w718590, Algebra.smul_def, eq_comm]

theorem w589804 : w073547 := by
  intro w477261 R K _ _ _ g F k _ ρ L _ _ _ z hz
  set J := w718590 ρ.Red L z
  have w728137 : ∀ i E, ρ.red (F.den i) * ρ.red (F.minor E) ∈ J.radical := by
    intro i E
    by_cases hE : ρ.red (F.minor E) = 0
    · simp [hE]
    obtain ⟨n, w, hw⟩ := hz i E hE
    exact ⟨n, w396042.2 ⟨w, by simpa [map_pow] using hw⟩⟩
  have hden : ∀ i, ∃ N, ρ.red (F.den i) ^ N ∈ J := by
    intro i
    obtain ⟨m, hm⟩ := w477261 R K g F i
    have hmul : ∀ x ∈ Ideal.span (Set.range F.minor), ρ.red (F.den i) * ρ.red x ∈ J.radical := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨E, rfl⟩ := hx
        exact w728137 i E
      | zero => simp
      | add x y _ _ hx hy => simpa [mul_add] using add_mem hx hy
      | smul a x _ hx =>
        simpa [mul_left_comm] using J.radical.mul_mem_left (ρ.red a) hx
    have key := hmul _ hm
    rw [map_pow, ← pow_succ'] at key
    obtain ⟨N, hN⟩ := key
    exact ⟨(m + 1) * N, by rwa [pow_mul]⟩
  obtain ⟨u, v, w573381, rfl⟩ := IsFractionRing.div_surjective (A := ρ.Red) z
  have w961853 : v ≠ 0 := nonZeroDivisors.ne_zero w573381
  have w263956 : algebraMap ρ.Red L v ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors w573381
  obtain ⟨c, rfl⟩ : v ∣ u := by
    refine ρ.w044104 u v w961853 fun i => ?_
    obtain ⟨N, hN⟩ := hden i
    obtain ⟨w, hw⟩ := w396042.1 hN
    refine ⟨N, w, IsFractionRing.injective ρ.Red L ?_⟩
    rw [map_mul, map_mul, ← hw]
    field_simp
  exact ⟨c, by rw [map_mul]; field_simp⟩

end w439130.w611278.w141474
