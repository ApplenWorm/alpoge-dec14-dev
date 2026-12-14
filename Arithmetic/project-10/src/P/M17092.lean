module

public import P.M22064

@[expose] public section

namespace w387988.w007212

private theorem w949315 {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (co : m.Coprime n)
    (F : ℕ → ℕ → ℝ) :
    ∑ a ∈ Finset.range (m * n), F (a % m) (a % n) =
      ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range n, F x y := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun a => (a % m, a % n)) (fun p => Nat.chineseRemainder co p.1 p.2)
    ?_ ?_ ?_ ?_ fun _ _ => rfl
  · intro a _
    simp [Nat.mod_lt _ (Nat.pos_of_ne_zero hm), Nat.mod_lt _ (Nat.pos_of_ne_zero hn)]
  · intro p _
    simpa using Nat.chineseRemainder_lt_mul co p.1 p.2 hm hn
  · intro a ha
    have ha : a < m * n := by simpa using ha
    exact (Nat.ModEq.eq_of_lt_of_lt
      (Nat.chineseRemainder_modEq_unique co (Nat.mod_modEq a m).symm (Nat.mod_modEq a n).symm)
      ha (Nat.chineseRemainder_lt_mul co _ _ hm hn)).symm
  · intro p hp
    have hp : p.1 < m ∧ p.2 < n := by simpa using hp
    ext
    · exact Eq.trans (Nat.chineseRemainder co p.1 p.2).prop.1 (Nat.mod_eq_of_lt hp.1)
    · exact Eq.trans (Nat.chineseRemainder co p.1 p.2).prop.2 (Nat.mod_eq_of_lt hp.2)

private theorem w672574 (a m : ℕ) : ((a % m : ℕ) : ℤ) ≡ a [ZMOD m] :=
  by rw [Int.natCast_mod]; exact Int.mod_modEq _ _

theorem w512652 : w814231 := by
  intro m n φ ψ hm hn co hφ hψ
  have hm0 : m ≠ 0 := by omega
  have w143865 : n ≠ 0 := by omega
  have hsum : ∑ a ∈ Finset.range (m * n), ∑ b ∈ Finset.range (m * n), φ a b * ψ a b =
      (∑ x ∈ Finset.range m, ∑ u ∈ Finset.range m, φ x u) *
        ∑ y ∈ Finset.range n, ∑ v ∈ Finset.range n, ψ y v := by
    calc ∑ a ∈ Finset.range (m * n), ∑ b ∈ Finset.range (m * n), φ a b * ψ a b
        = ∑ a ∈ Finset.range (m * n), ∑ b ∈ Finset.range (m * n),
            φ ↑(a % m) ↑(b % m) * ψ ↑(a % n) ↑(b % n) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [hφ _ _ _ _ (w672574 a m) (w672574 b m),
            hψ _ _ _ _ (w672574 a n) (w672574 b n)]
      _ = ∑ x ∈ Finset.range m, ∑ y ∈ Finset.range n, ∑ u ∈ Finset.range m,
            ∑ v ∈ Finset.range n, φ x u * ψ y v := by
          rw [w949315 hm0 w143865 co
            (fun x y => ∑ b ∈ Finset.range (m * n), φ x ↑(b % m) * ψ y ↑(b % n))]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          exact w949315 hm0 w143865 co (fun u v => φ x u * ψ y v)
      _ = _ := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_mul_sum]
  simp only [w483467, hsum]
  push_cast
  field_simp

end w387988.w007212
