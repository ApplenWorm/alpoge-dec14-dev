import P.M10496
import P.M93010

namespace w439130.V.w618655.v477383
open w439130.V.v801307
open Fintype (card)

theorem w107240 : w546717 := by
  intro hP hCD G G' hGG' hSR ζ φ _ _ d A g C hg w376090
  obtain ⟨⟨hmono, w462571⟩, w571671⟩ := hGG'
  have w547274 : ∀ b, b + 2 ≤ G b := fun b =>
    (Nat.le_self_pow (by omega) (b + 2)).trans (w462571 b)
  have w759487 : id ≤ G := fun b => (Nat.le_add_right b 2).trans (w547274 b)
  have w839725 : g + 2 ≤ G g := w547274 g
  have h5 : 5 * G g ≤ G (G g) := by
    have h1 : (G g + 2) ^ 2 ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := w462571 (G g)
    nlinarith
  have w729139 : (5 * G g) ^ 5 ≤ G' g :=
    calc (5 * G g) ^ 5 ≤ (5 * G g + 2) ^ (5 * G g + 2) :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (5 * G g) := w462571 _
      _ ≤ G^[3] g := hmono h5
      _ ≤ G^[3] (G^[96] g) := hmono.iterate 3 (Function.id_le_iterate_of_id_le w759487 96 g)
      _ = G^[99] g := (Function.iterate_add_apply G 3 96 g).symm
      _ ≤ G' g := w571671 g
  have w375690 : d ≤ g := by omega
  have w429106 : (g : ℝ) + 2 ≤ G g := by exact_mod_cast w839725
  refine ⟨(5 * G g) ^ 5, w729139, w350449 w692435 hP hCD d A _ C (G d) (G g)
    (fun F _ _ hd x m hm => hd ▸ hSR F x m hm) (by linarith) ?_ ?_ ?_ ?_ (by linarith) ?_ ?_⟩
  · have : (d : ℝ) ≤ g := by exact_mod_cast w375690
    linarith
  · have : (card ζ : ℝ) ≤ g := by exact_mod_cast (by omega : card ζ ≤ g)
    linarith
  · have : (card φ : ℝ) ≤ g := by exact_mod_cast (by omega : card φ ≤ g)
    linarith
  · have : (A : ℝ) ≤ g := by exact_mod_cast (by omega : A ≤ g)
    linarith
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmono w375690
  · push_cast
    nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (G g)) 5]

end w439130.V.w618655.v477383
