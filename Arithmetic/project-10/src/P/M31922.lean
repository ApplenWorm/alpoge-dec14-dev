module

public import P.M78254

@[expose] public section

namespace w387988

private lemma w066749 {L : PeriodPair} {x : ℂ} (hx : x ∈ L.lattice) :
    2 * x ∈ L.lattice := by
  simpa [two_mul] using add_mem hx hx

private lemma w556903 (w582620 : w017783) {L L' : PeriodPair} {s : Finset ℂ}
    (w317217 : w464293 L L' s) (heven : Even s.card) {x : ℂ} (hx : x ∈ L'.lattice)
    (w951793 : 2 * x ∈ L.lattice) : x ∈ L.lattice := by
  obtain ⟨k, hk⟩ := heven
  have hmul := w582620 L L' s w317217 x hx
  have hsub := sub_mem hmul (Submodule.smul_mem L.lattice (k : ℤ) w951793)
  convert hsub using 1
  rw [hk, zsmul_eq_mul]
  push_cast
  ring

private lemma w724177 (L : PeriodPair) :
    L.ω₁ / 2 + L.ω₂ / 2 ∉ L.lattice := by
  have h := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).not.mpr (by norm_num)
  rwa [show ((1 / 2 : ℚ) : ℂ) * L.ω₁ + ((1 / 2 : ℚ) : ℂ) * L.ω₂ = L.ω₁ / 2 + L.ω₂ / 2 by
    push_cast; ring] at h

theorem w339661 : w209190 := by
  intro w582620 w543468 w177808 L L' s hle heven hs hinj hcov
  have w317217 : w464293 L L' s := ⟨hle, hs, hinj, hcov⟩
  set a := L.ω₁ / 2
  set b := L.ω₂ / 2
  have w536068 : 2 * a ∈ L.lattice := by simpa [a, mul_div_cancel₀] using L.ω₁_mem_lattice
  have h2b : 2 * b ∈ L.lattice := by simpa [b, mul_div_cancel₀] using L.ω₂_mem_lattice
  have ha : a ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have hb : b ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have hab : a + b ∉ L.lattice := w724177 L
  have w491245 : 2 * (a + b) ∈ L.lattice := by rw [mul_add]; exact add_mem w536068 h2b
  have hnot : ∀ c, 2 * c ∈ L.lattice → c ∉ L.lattice → c ∉ L'.lattice := fun c w957186 hc hc' ↦
    hc (w556903 w582620 w317217 heven hc' w957186)
  set z := L'.ω₁ / 4
  have hz : 2 * z ∉ L'.lattice := by
    rw [show 2 * z = L'.ω₁ / 2 by ring]
    exact L'.ω₁_div_two_notMem_lattice
  have w100591 : ∀ c, 2 * c ∈ L'.lattice → z + c ∉ L'.lattice := fun c hc h ↦ hz (by
    convert sub_mem (w066749 h) hc using 1
    ring)
  have hzt : ∀ t ∈ s, 2 * (z + t) ∉ L.lattice := fun t ht h ↦ hz (by
    convert sub_mem (hle h) (w066749 (hs t ht).1) using 1
    ring)
  have hT := fun c hc ↦ w543468 L L' s w317217 heven (z + c) (w100591 c hc)
  have h0 := w543468 L L' s w317217 heven z (by simpa using w100591 0 (by simp))
  have w728137 := congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 (hT a (hle w536068)))
    (hT b (hle h2b))) (hT (a + b) (hle w491245))
  have w220495 : ∀ t ∈ s, L.derivWeierstrassP (z + t) * L.derivWeierstrassP (z + a + t) *
      L.derivWeierstrassP (z + b + t) * L.derivWeierstrassP (z + (a + b) + t) =
        w027482 L := fun t ht ↦ by
    rw [add_right_comm z a, add_right_comm z b, add_right_comm z (a + b)]
    exact w177808 L a b w536068 h2b ha hb hab (z + t) (hzt t ht)
  have hL := w177808 L a b w536068 h2b ha hb hab z (fun h ↦ hz (hle h))
  have hL' := w177808 L' a b (hle w536068) (hle h2b) (hnot a w536068 ha) (hnot b h2b hb)
    (hnot (a + b) w491245 hab) z hz
  change w027482 L' * _ = w027482 L ^ _
  rw [← hL', pow_succ (w027482 L) s.card,
    ← Finset.prod_const (b := w027482 L), ← Finset.prod_congr rfl w220495, ← hL]
  simp only [Finset.prod_mul_distrib]
  linear_combination -w728137

end w387988
