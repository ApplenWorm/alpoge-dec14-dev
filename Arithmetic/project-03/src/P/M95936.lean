module
public import P.M93135

@[expose] public section

namespace w439130.w250134.w618655
open MvPolynomial w439130.V.w618655
open Fintype (card)

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : v992012 g P)
    (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w069882 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : w596923 g q) (hg : g ≤ g') : w596923 g' q :=
  ⟨h.1.trans hg, fun k => w586498 (h.2 k) hg⟩

private theorem w104940 {τ R : Type} [CommRing R] {g g' : ℕ} {w : τ → R} {x : R}
    (h : w673211 g w x) (hg : g ≤ g') : w673211 g' w x := by
  obtain ⟨ν, hν, w713276, hx⟩ := h
  exact ⟨ν, w069882 hν hg, w713276, hx⟩

private theorem w587752 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : v810778 ι} {g g' : ℕ}
    (h : 𝒟.v686540 g) (hg : g ≤ g') : 𝒟.v686540 g' :=
  ⟨h.card_le.trans hg, fun l => w069882 (h.bounded l) hg, h.pos,
    w586498 h.w792418 hg, h.w531426, h.w654845⟩

private theorem w398365 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {k l : ℕ} (w794563 : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b :=
  monotone_nat_of_le_succ (f := fun j => G^[j] b)
    (fun j => by simpa only [Function.iterate_succ_apply'] using w398365 hG _) w794563

private theorem w242696 (hE : v692391) {G : ℕ → ℕ} (hG : w767388 G) (hT : v518328 G)
    (hC : w209125 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {g : ℕ}
    {S : Set (MvPolynomial ι ℤ)} {D : MvPolynomial ι ℤ} {t : ι → F} (hι : card ι ≤ g)
    (hS : w292010 g S) (hD : v992012 g D) (ht : w922406 S t) (w378312 : aeval t D ≠ 0)
    (n : ℕ) (T : Finset ι) (h : ℕ) (hn : T.card = n) (hgh : g ≤ h)
    (hroots : ∀ l ∉ T, w673211 h (fun i : T => t i) (t l)) :
    ∃ 𝒟 : v810778 ι, 𝒟.v686540 (G^[2 * n + 1] h) ∧ 𝒟.w470615 t S D := by
  induction n using Nat.strong_induction_on generalizing T h with
  | _ n ih =>
  rcases hC ι F h S D t T (hι.trans hgh) (fun q hq => w586498 (hS q hq) hgh)
    (w586498 hD hgh) ht w378312 hroots with ⟨𝒟, hs, w125360⟩ | hex
  · exact ⟨𝒟, w587752 hs (w496146 hG (k := 1) (by omega) h), w125360⟩
  obtain ⟨i, hi, hri⟩ := hE ι F (G h) T t hex
  have w143865 : 0 < n := hn ▸ Finset.card_pos.2 ⟨i, hi⟩
  have w941003 := w398365 hG (G h)
  obtain ⟨𝒟, hs, w125360⟩ := ih (n - 1) (by omega) (T.erase i) (G (G h))
    (by rw [Finset.card_erase_of_mem hi, hn]) (hgh.trans ((w398365 hG h).trans w941003))
    fun l hl => by
      by_cases hli : l = i
      · subst hli
        exact w104940 hri w941003
      · exact hT ι F (G h) T i t (t l) hi hri (w104940
          (hroots l fun w180663 => hl (Finset.mem_erase.2 ⟨hli, w180663⟩)) (w398365 hG h))
  refine ⟨𝒟, ?_, w125360⟩
  rwa [show G (G h) = G^[2] h from rfl, ← Function.iterate_add_apply,
    show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega] at hs

theorem w759685 : w916577 := by
  intro hE G G' w513829 hT hC ι F _ _ _ _ g S D t hι hS hD ht w378312
  obtain ⟨𝒟, hs, w125360⟩ := w242696 hE w513829.1 hT hC hι hS hD ht w378312 (card ι) Finset.univ g
    Finset.card_univ le_rfl fun l hl => absurd (Finset.mem_univ l) hl
  refine ⟨𝒟, w587752 hs ?_, w125360⟩
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have w015207 : 2 * card ι + 1 ≤ G^[99] g :=
    calc 2 * card ι + 1 ≤ G^[1] g := by
          have := w513829.1.2 g
          simp only [Function.iterate_one]
          nlinarith
      _ ≤ G^[99] g := w496146 w513829.1 (by omega) g
  exact (w496146 w513829.1 w015207 g).trans (w513829.2 g)

end w439130.w250134.w618655
