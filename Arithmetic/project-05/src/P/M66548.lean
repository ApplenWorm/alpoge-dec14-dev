module
public import P.M27215
public import P.M67060
public import P.M29662
public import P.M33931
public import P.M77260
public import P.M25951

@[expose] public section

namespace w387988

open w351061

def w144507 (w475049 w894204 : ℕ) : ℕ :=
  max (w152163 w475049) (max (w011413 w894204) (max w639051 2))

theorem w488348 {w475049 w119288 w894204 w754086 : ℕ} (h2 : w475049 ≤ w119288) (w715732 : w894204 ≤ w754086) :
    w144507 w475049 w894204 ≤ w144507 w119288 w754086 :=
  max_le_max (w328556 h2) (max_le_max (w690719 w715732) le_rfl)

theorem w000179 : Primrec₂ w144507 :=
  Primrec.nat_max.comp (w085449.comp Primrec.fst)
    (Primrec.nat_max.comp (w490036.comp Primrec.snd) (Primrec.const _))

theorem w834590 {K : ℕ → ℕ → ℕ → ℕ} (hK : w437712 K) {n : ℕ} {l : List ℕ}
    (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n) (w728137 : (l.map Nat.factorial).prod = n.factorial) :
    n < w144507 (K 2 2 1) (K 100 (Nat.factorial 100) 1) := by
  refine lt_of_not_ge fun hle => ?_
  simp only [w144507, max_le_iff] at hle
  obtain ⟨h1, h2, h3, h4⟩ := hle
  obtain ⟨m, b, l', hm, hmn, -, w367314, hbl, hl', w689457⟩ := w850782 h4 hl w728137
  have hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b := by
    intro p pp hd
    rw [← w689457] at hd
    exact w197377 (fun a ha => (hl' a ha).2) pp hd
  have hdvd : b.factorial ∣ n.descFactorial m := by
    rw [← w689457]
    exact List.dvd_prod (List.mem_map.2 ⟨b, hbl, rfl⟩)
  rcases lt_or_ge m 100 with w725932 | w725932
  · exact w656812 hK n m b h1 hm w725932 hmn hp hdvd
  rcases le_or_gt (m : ℝ) (10 * Real.logb 2 n) with w463900 | w463900
  · exact w658276 hK n m b h2 w725932 hmn w463900 hp hdvd
  · exact w454875 n m b l' h3 hmn w367314 w463900 hl' hbl w689457

theorem w239905 {K : ℕ → ℕ → ℕ → ℕ} (hK : w437712 K) :
    w907644 := by
  refine Set.Finite.subset
    (Finset.range (w144507 (K 2 2 1) (K 100 (Nat.factorial 100) 1))).finite_toSet ?_
  rintro n ⟨l, hl, w728137⟩
  simpa using w834590 hK hl w728137

theorem w004049 {α : Type} [Primcodable α] {w475049 w894204 : α → ℕ} (h2 : Computable w475049)
    (w715732 : Computable w894204) : Computable fun x => w144507 (w475049 x) (w894204 x) :=
  w000179.to_comp.comp h2 w715732

theorem w873692 {α : Type} [Primcodable α] {K : α → ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun p : α × ℕ × ℕ × ℕ => K p.1 p.2.1 p.2.2.1 p.2.2.2) :
    Computable fun x => w144507 (K x 2 2 1) (K x 100 (Nat.factorial 100) 1) := by
  have h2 : Computable fun x => K x 2 2 1 :=
    hK.comp (Computable.pair Computable.id (Computable.const ((2, 2, 1) : ℕ × ℕ × ℕ)))
  have w715732 : Computable fun x => K x 100 (Nat.factorial 100) 1 :=
    hK.comp (Computable.pair Computable.id
      (Computable.const ((100, Nat.factorial 100, 1) : ℕ × ℕ × ℕ)))
  exact w004049 h2 w715732

theorem w907875 : w861481 := fun h =>
  (w793366 h).elim fun _ hK =>
    w239905 hK

end w387988
