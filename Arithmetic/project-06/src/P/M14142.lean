module
public import P.M04412

@[expose] public section

namespace w439130.V.w618655.v477383
open w439130.V.v756704
open Fintype (card)

namespace w283774

def w134502 {Φ B : Type} {s : ℕ} (x : B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) : v943885 Φ B s :=
  ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2⟩

def w171996 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) : Finset (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ) :=
  Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ Fintype.piFinset (fun _ => Finset.Icc (-(g : ℤ)) g) ×ˢ
    Finset.range (g + 1) ×ˢ Finset.range (g + 1)

theorem w743094 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    {κ : v943885 Φ B s | w216022 g κ} ⊆ w134502 '' (w171996 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)) := by
  intro κ hκ
  obtain ⟨he, hN⟩ := hκ
  refine ⟨(κ.frame, κ.top, κ.side, κ.e, κ.ε, κ.N), ?_, rfl⟩
  simp only [w171996, Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, Finset.coe_range,
    Set.mem_Iio, Fintype.coe_piFinset, Set.mem_pi, Finset.coe_Icc, Set.mem_Icc, true_and]
  refine ⟨fun i _ => ?_, by omega, by omega⟩
  have := he i
  omega

theorem v410400 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) :
    (w171996 Φ B s g).card = card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1))))) := by
  have hI : (Finset.Icc (-(g : ℤ)) g).card = 2 * g + 1 := by
    rw [Int.card_Icc]; omega
  simp [w171996, Finset.card_product, Fintype.card_piFinset, hI]

theorem w086474 (Φ B : Type) [Fintype Φ] [Fintype B] (s g : ℕ) (h : s + card Φ + card B ≤ g) :
    (w171996 Φ B s g).card ≤ (g + 2) ^ (2 * g + 5) := by
  rw [v410400]
  have h1 : 2 * g + 1 ≤ (g + 2) ^ 2 := by nlinarith
  have h2 : (2 * g + 1) ^ s ≤ (g + 2) ^ (2 * g) := by
    calc (2 * g + 1) ^ s ≤ ((g + 2) ^ 2) ^ s := Nat.pow_le_pow_left h1 s
      _ = (g + 2) ^ (2 * s) := by rw [← pow_mul, mul_comm]
      _ ≤ (g + 2) ^ (2 * g) := Nat.pow_le_pow_right (by omega) (by omega)
  calc card B * (card Φ * (2 * ((2 * g + 1) ^ s * ((g + 1) * (g + 1)))))
      ≤ (g + 2) * ((g + 2) * ((g + 2) * ((g + 2) ^ (2 * g) * ((g + 2) * (g + 2))))) := by
        gcongr <;> omega
    _ = (g + 2) ^ (2 * g + 5) := by ring

theorem v190449 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem w300267 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : (g + 2) ^ (2 * g + 5) ≤ G (G g) := by
  have hc : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h1 : 2 * g + 5 ≤ G g + 2 := by nlinarith
  have h2 : g + 2 ≤ G g + 2 := by nlinarith
  calc (g + 2) ^ (2 * g + 5) ≤ (g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) h1
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h2 _
    _ ≤ G (G g) := hG.2 (G g)

theorem w016201 {G : ℕ → ℕ} (hG : w767388 G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (v190449 hG _)

theorem w511703 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) : G (G g) ≤ G^[99] g := by
  have h : G^[99] g = G^[97] (G^[2] g) := Function.iterate_add_apply G 97 2 g
  rw [h]
  exact w016201 hG 97 _

end w283774

open w283774 in
theorem w131178 : w283774 := by
  intro G G' hL Φ B _ _ s g h
  have hsub := w743094 Φ B s g
  have hfin := (w171996 Φ B s g).finite_toSet.image w134502
  refine ⟨hfin.subset hsub, ?_⟩
  calc {κ : v943885 Φ B s | w216022 g κ}.ncard
      ≤ (w134502 '' (w171996 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ))).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (w171996 Φ B s g : Set (B × Φ × Bool × (Fin s → ℤ) × ℕ × ℕ)).ncard := Set.ncard_image_le (Finset.finite_toSet _)
    _ = (w171996 Φ B s g).card := Set.ncard_coe_finset _
    _ ≤ (g + 2) ^ (2 * g + 5) := w086474 Φ B s g h
    _ ≤ G (G g) := w300267 hL.1 g
    _ ≤ G^[99] g := w511703 hL.1 g
    _ ≤ G' g := hL.2 g

end w439130.V.w618655.v477383
