import P.M87680

noncomputable section

namespace w439130.w559789

open w439130.w469703 w439130.w057554
open Classical

namespace w823902

theorem w295601 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : w875373 (x * y) = w875373 x + w875373 y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [w875373, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]

section
variable {F : Type} [Field F] {w : Valuation F Γ}

theorem w775305 {t : F} (ht : Odd (w875373 (w t))) (a b : F) :
    w (a ^ 2 + t * b ^ 2) = max (w a ^ 2) (w t * w b ^ 2) := by
  have w846707 : w t ≠ 0 := by
    intro h; rw [h] at ht; simp [w875373] at ht
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg w875373 h
  rw [pow_two, pow_two, w295601 ha' ha', w295601 w846707 (mul_ne_zero hb' hb'), w295601 hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega

theorem v817012 {x y x' y' : F} (h : w x ≤ w y) (h' : w x' ≤ w y') : w (x * x') ≤ w (y * y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'

theorem w858843 {x y x' y' : F} (h : w x ≤ w y) (hx : x' = x) (hy : y = y') : w x' ≤ w y' := by
  subst hx hy; exact h

theorem w885592 {x y : F} (h : w (x ^ 2) ≤ w (y ^ 2)) : w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h

theorem w038404 {x y : F} (h : w x ≤ w y) : w (x ^ 2) ≤ w (y ^ 2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2

theorem v707039 {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) : w (x + y) ≤ w r :=
  Valuation.map_add_le w hx hy

def w943200 (w : Valuation F Γ) (r T : F) : Prop := w (T ^ 2) ≤ w (2 * r ^ 2)

theorem w943200.add {r x y : F} (hx : w943200 w r x) (hy : w943200 w r y) : w943200 w r (x + y) := by
  unfold w943200 at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx

theorem w943200.v480196 {r x : F} (hx : w943200 w r x) : w943200 w r (-x) := by
  unfold w943200 at *; rwa [neg_sq]

theorem w943200.v121055 {r x y : F} (hx : w943200 w r x) (hy : w943200 w r y) : w943200 w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.v480196

theorem w943200.v665726 {r : F} : w943200 w r 0 := by
  unfold w943200; simp

theorem w943200.congr {r x y : F} (hx : w943200 w r x) (h : x = y) : w943200 w r y := h ▸ hx

end
end w823902
namespace w823902
section
variable {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)

structure v724991 : Prop where
  two : (2 : F) ≠ 0
  small : w 2 < 1
  add : ∀ x y, w (δ (x + y) - δ x - δ y) ≤ w 2 * max (w x) (w y)
  mul : ∀ x y, w (δ (x * y) - x * δ y - y * δ x) ≤ w 2 * (w x * w y)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

variable (t : F)

def X (g A B C : F) : F := (δ g - 2 * A * δ A - 2 * t * B * δ B - B ^ 2 * δ t) / 2 - C - δ C

def Q (g A B C : F) : F := A ^ 2 * t * B ^ 2 + X δ t g A B C ^ 2

def w070497 (r g A B C : F) : Prop :=
  g = A ^ 2 + t * B ^ 2 + 2 * C ∧ w (A ^ 2) ≤ w r ∧ w (t * B ^ 2) ≤ w r ∧ w C ≤ w r

variable {w δ t}

theorem v724991.v847862 (H : v724991 w δ) : w 2 ≤ w 1 := by rw [map_one]; exact H.small.le

theorem v724991.w542240 (H : v724991 w δ) {x y : F} (h : w x ≤ w y) : w (2 * x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.v847862 h).trans (by rw [map_one, one_mul])

theorem v724991.w755921 (H : v724991 w δ) {x y : F} (h : w x ≤ w (2 * y)) : w (x / 2) ≤ w y := by
  have h2 : 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]

theorem v724991.w717726 (H : v724991 w δ) (x y : F) : w (δ (x * y) - x * δ y - y * δ x) ≤ w (2 * (x * y)) := by
  rw [map_mul, map_mul]; exact H.mul x y

theorem v724991.w854144 (H : v724991 w δ) (x : F) : w (δ (x ^ 2) - 2 * x * δ x) ≤ w (2 * x ^ 2) := by
  have := H.w717726 x x
  rw [← pow_two] at this
  convert this using 2; ring

theorem v724991.v663444 (H : v724991 w δ) {x y r : F} (hx : w x ≤ w r) (hy : w y ≤ w r) :
    w (δ (x + y) - δ x - δ y) ≤ w (2 * r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))

theorem v724991.w188036 (H : v724991 w δ) : w (δ 2 - 2) ≤ w (2 * 2) := by
  rw [map_mul]; exact H.prime

theorem v724991.w610292 (H : v724991 w δ) {r g A B C : F} (hd : w070497 w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C : w (2 * C) ≤ w r := H.w542240 hC
  have hAB : w (A ^ 2 + t * B ^ 2) ≤ w r := v707039 hA hB
  have e : X δ t (A ^ 2 + t * B ^ 2 + 2 * C) A B C =
      (δ (A ^ 2 + t * B ^ 2 + 2 * C) - δ (A ^ 2 + t * B ^ 2) - δ (2 * C)) / 2 +
      (δ (A ^ 2 + t * B ^ 2) - δ (A ^ 2) - δ (t * B ^ 2)) / 2 +
      (δ (A ^ 2) - 2 * A * δ A) / 2 + (δ (t * B ^ 2) - t * δ (B ^ 2) - B ^ 2 * δ t) / 2 +
      t * (δ (B ^ 2) - 2 * B * δ B) / 2 + (δ (2 * C) - 2 * δ C - C * δ 2) / 2 +
      C * (δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine v707039 (v707039 (v707039 (v707039 (v707039 (v707039 ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.w755921 (H.v663444 hAB h2C)
  · exact H.w755921 (H.v663444 hA hB)
  · exact H.w755921 ((H.w854144 A).trans (v817012 le_rfl hA))
  · exact H.w755921 ((H.w717726 t (B ^ 2)).trans (v817012 le_rfl hB))
  · exact H.w755921 ((v817012 (le_refl (w t)) (H.w854144 B)).trans (w858843 (v817012 le_rfl hB) (by ring) rfl))
  · exact H.w755921 ((H.w717726 2 C).trans (v817012 le_rfl h2C))
  · exact H.w755921 ((v817012 (le_refl (w C)) H.w188036).trans (w858843 (v817012 le_rfl h2C) (by ring) rfl))

end
end w823902
namespace w823902
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem v724991.w022029 (H : v724991 w δ) {x r : F} (h : w (x ^ 2) ≤ w (r ^ 2)) : w943200 w r (2 * x) := by
  have := v817012 (le_refl (w 2)) (H.w542240 h)
  unfold w943200; exact w858843 this (by ring) rfl

theorem w218320 {x r : F} (h : w (x ^ 2) ≤ w (2 * r ^ 2)) : w943200 w r x := h

theorem v724991.w898074 (H : v724991 w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (r ^ 2)) :
    w943200 w r (k * (δ (x * y) - x * δ y - y * δ x)) := by
  have h1 := w038404 (v817012 (le_refl (w k)) (H.w717726 x y))
  have h2 := H.w022029 h
  unfold w943200 at *; exact h1.trans (w858843 h2 (by ring) rfl)

theorem v724991.w072507 (H : v724991 w δ) {k x y r : F} (h : w ((k * x * y) ^ 2) ≤ w (2 * r ^ 2)) :
    w943200 w r (k * (δ (x * y) - x * δ y - y * δ x) / 2) := by
  have h1 := v817012 (le_refl (w k)) (H.w717726 x y)
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k * (2 * (x * y)) = 2 * (k * x * y) by ring)))
  unfold w943200; exact h2.trans h

theorem v724991.w092574 (H : v724991 w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (2 * r ^ 2)) :
    w943200 w r (k * (δ (x ^ 2) - 2 * x * δ x) / 2) := by
  have h1 := v817012 (le_refl (w k)) (H.w854144 x)
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k * (2 * x ^ 2) = 2 * (k * x ^ 2) by ring)))
  unfold w943200; exact h2.trans h

theorem v724991.w628856 (H : v724991 w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    w943200 w r (k * (δ 2 - 2) / 2) := by
  have h1 := v817012 (le_refl (w k)) H.w188036
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k * (2 * 2) = 2 * (2 * k) by ring)))
  have h3 := H.w022029 h
  unfold w943200 at *; exact h2.trans h3

theorem v277216 (x y : F) : ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩

theorem v724991.w517930 (H : v724991 w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : w943200 w r (k * (δ (x + y) - δ x - δ y)) := by
  obtain ⟨s, hxs, w336925, hs⟩ := v277216 (w := w) x y
  have h1 := w038404 (v817012 (le_refl (w k)) (H.v663444 hxs w336925))
  have w099518 : w ((k * s) ^ 2) ≤ w (r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.w022029 w099518
  unfold w943200 at *; exact h1.trans (w858843 h2 (by ring) rfl)

theorem v724991.w588856 (H : v724991 w δ) {k x y r : F} (hx : w ((k * x) ^ 2) ≤ w (2 * r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (2 * r ^ 2)) : w943200 w r (k * (δ (x + y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, w336925, hs⟩ := v277216 (w := w) x y
  have h1 := v817012 (le_refl (w k)) (H.v663444 hxs w336925)
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k * (2 * s) = 2 * (k * s) by ring)))
  have w099518 : w ((k * s) ^ 2) ≤ w (2 * r ^ 2) := by rcases hs with rfl | rfl <;> assumption
  unfold w943200; exact h2.trans w099518

theorem w943200.le (H : v724991 w δ) {r x : F} (h : w943200 w r x) : w x ≤ w r :=
  w885592 (h.trans (H.w542240 le_rfl))

end
end w823902
namespace w823902
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem v724991.drop (H : v724991 w δ) {x y : F} (h : w x ≤ w (2 * y)) : w x ≤ w y :=
  h.trans (H.w542240 le_rfl)

theorem v724991.v038025 (H : v724991 w δ) (ht : Odd (w875373 (w t))) {r A B α β D : F}
    (he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β))
    (hA : w (A ^ 2) ≤ w r) (hB : w (t * B ^ 2) ≤ w r) (hD : w D ≤ w r) :
    w (α ^ 2) ≤ w (2 * r) ∧ w (t * β ^ 2) ≤ w (2 * r) := by
  have ho := w775305 ht α β
  have hα : w (α ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ : w (t * β ^ 2) ≤ w (α ^ 2 + t * β ^ 2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS : w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key : ∀ u, w (u ^ 2) ≤ w (r * (α ^ 2 + t * β ^ 2)) →
      w (α ^ 2 + t * β ^ 2) ≤ w (2 * u) → w (α ^ 2 + t * β ^ 2) ≤ w (2 * r) := by
    intro u hu h
    by_cases h0 : w (α ^ 2 + t * β ^ 2) = 0
    · rw [h0]; exact zero_le
    have h1 := (v817012 h h).trans (w858843 (v817012 (le_refl (w (2 * 2))) hu) (by ring)
      (show (2 : F) * 2 * (r * (α ^ 2 + t * β ^ 2)) = 2 * 2 * r * (α ^ 2 + t * β ^ 2) by ring))
    have w860464 : w (α ^ 2 + t * β ^ 2) * w (α ^ 2 + t * β ^ 2) ≤
        w (2 * 2 * r) * w (α ^ 2 + t * β ^ 2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right w860464 (zero_lt_iff.mpr h0)).trans
      (w858843 (H.w542240 (le_refl (w (2 * r)))) (by ring) rfl)
  have hle : w (α ^ 2 + t * β ^ 2) ≤
      max (max (w (2 * D)) (w (2 * (A * α)))) (w (2 * (t * B * β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (v817012 le_rfl hD)
    · exact key (A * α) (w858843 (v817012 hA hα) (by ring) rfl) h'
  · exact key (t * B * β) (w858843 (v817012 hB hβ) (by ring) rfl) h

theorem v724991.v584265 [CharZero F] (H : v724991 w δ) (ht : Odd (w875373 (w t))) {r g A B C A' B' C' : F}
    (h1 : w070497 w t r g A B C) (h2 : w070497 w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2 * r ^ 2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have w110546 : w070497 w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A + α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B + β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD : w D ≤ w r := by
    have e : D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he : α ^ 2 + t * β ^ 2 = 2 * D - 2 * (A * α) - 2 * (t * B * β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.v038025 ht he hA hB hD
  have w238798 : w ((A * α) ^ 2) ≤ w (r ^ 2) := H.drop (w858843 (v817012 hA hα) (by ring) (by ring))
  have w117570 : w ((t * B * β) ^ 2) ≤ w (r ^ 2) := H.drop (w858843 (v817012 hB hβ) (by ring) (by ring))
  have hα2 : w ((α ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (w858843 (w038404 hα) rfl (by ring))
  have w117257 : w ((t * β ^ 2) ^ 2) ≤ w (2 * r ^ 2) :=
    H.drop (w858843 (w038404 hβ) rfl (by ring))
  have hU : w943200 w r (2 * (A * α) + α ^ 2) := (H.w022029 w238798).add hα2
  have hW : w943200 w r (t * (2 * (B * β) + β ^ 2)) :=
    ((H.w022029 w117570).add w117257).congr (by ring)
  have w721042 : w (2 * (A * α) + α ^ 2) ≤ w (2 * r) := v707039 (v817012 le_rfl (w885592 w238798)) hα
  have w537358 : w (t * (2 * (B * β) + β ^ 2)) ≤ w (2 * r) :=
    w858843 (v707039 (v817012 le_rfl (w885592 w117570)) hβ) (by ring) rfl
  have hδ : δ (2 * D) = δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) :=
    congrArg δ (by linear_combination -he)
  have hX : w943200 w r (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    have e : X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D) =
        A * α + t * B * β +
        -(A + α) * (δ (A + α) - δ A - δ α) +
        -(t * (B + β)) * (δ (B + β) - δ B - δ β) +
        1 * (δ (C' + D) - δ C' - δ D) +
        -1 * (δ (2 * D) - 2 * δ D - D * δ 2) / 2 +
        -D * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2 + t * (2 * (B * β) + β ^ 2)) - δ (2 * (A * α) + α ^ 2) -
          δ (t * (2 * (B * β) + β ^ 2))) / 2 +
        1 * (δ (A * α) - A * δ α - α * δ A) +
        A * α * (δ 2 - 2) / 2 +
        1 * (δ (2 * (A * α)) - 2 * δ (A * α) - A * α * δ 2) / 2 +
        1 * (δ (2 * (A * α) + α ^ 2) - δ (2 * (A * α)) - δ (α ^ 2)) / 2 +
        1 * (δ (α ^ 2) - 2 * α * δ α) / 2 +
        1 * (δ (t * (2 * (B * β) + β ^ 2)) - t * δ (2 * (B * β) + β ^ 2) -
          (2 * (B * β) + β ^ 2) * δ t) / 2 +
        t * (δ (B * β) - B * δ β - β * δ B) +
        t * (B * β) * (δ 2 - 2) / 2 +
        t * (δ (2 * (B * β)) - 2 * δ (B * β) - B * β * δ 2) / 2 +
        t * (δ (2 * (B * β) + β ^ 2) - δ (2 * (B * β)) - δ (β ^ 2)) / 2 +
        t * (δ (β ^ 2) - 2 * β * δ β) / 2 := by
      unfold X; linear_combination (1 / 2 : F) * hδ
    rw [e]
    repeat' refine w943200.add ?_ ?_
    · exact w218320 (w858843 (v817012 hA hα) (by ring) (by ring))
    · exact w218320 (w858843 (v817012 hB hβ) (by ring) (by ring))
    · exact H.w517930 (w858843 (v817012 hA' hA) (by ring) (by ring))
        (H.drop (w858843 (v817012 hA' hα) (by ring) (by ring)))
    · exact H.w517930 (w858843 (v817012 hB' hB) (by ring) (by ring))
        (H.drop (w858843 (v817012 hB' hβ) (by ring) (by ring)))
    · exact H.w517930 (w858843 (w038404 hC') (by ring) rfl) (w858843 (w038404 hD) (by ring) rfl)
    · exact H.w072507 (w858843 (H.w022029 (w038404 hD)) (by ring) rfl)
    · exact H.w628856 (w858843 (w038404 hD) (by ring) rfl)
    · exact H.w588856 (w858843 hU (by ring) rfl) (w858843 hW (by ring) rfl)
    · exact H.w898074 (w858843 w238798 (by ring) rfl)
    · exact H.w628856 w238798
    · exact H.w072507 (w858843 (H.w022029 w238798) (by ring) rfl)
    · exact H.w588856 (w858843 (H.w022029 w238798) (by ring) rfl) (w858843 hα2 (by ring) rfl)
    · exact H.w092574 (w858843 hα2 (by ring) rfl)
    · exact H.w072507 (w858843 hW (by ring) rfl)
    · exact H.w898074 (w858843 w117570 (by ring) rfl)
    · exact H.w628856 (w858843 w117570 (by ring) rfl)
    · exact H.w072507 (w858843 (H.w022029 w117570) (by ring) rfl)
    · exact H.w588856 (w858843 (H.w022029 w117570) (by ring) rfl) (w858843 w117257 (by ring) rfl)
    · exact H.w092574 (w858843 w117257 (by ring) rfl)
  have hX1 := H.w610292 w110546
  have e : Q δ t g (A + α) (B + β) C' - Q δ t g A B (C' + D) =
      A ^ 2 * (t * (2 * (B * β) + β ^ 2)) + (2 * (A * α) + α ^ 2) * (t * B ^ 2) +
      (2 * (A * α) + α ^ 2) * (t * (2 * (B * β) + β ^ 2)) +
      (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) ^ 2 +
      2 * X δ t g A B (C' + D) * (X δ t g (A + α) (B + β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine v707039 (v707039 (v707039 (v707039 ?_ ?_) ?_) hX) ?_
  · exact w858843 (v817012 hA w537358) rfl (by ring)
  · exact w858843 (v817012 w721042 hB) rfl (by ring)
  · exact H.drop (w858843 (v817012 w721042 w537358) rfl (by ring))
  · exact w858843 (v817012 (v817012 (le_refl (w 2)) hX1) (w943200.le H hX)) rfl (by ring)

end
end w823902
namespace w823902
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem w070497.mono {s r g A B C : F} (h : w070497 w t s g A B C) (hs : w s ≤ w r) : w070497 w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩

theorem v724991.w128699 (H : v724991 w δ) {k x y r : F} (hx : w ((k * (x - y)) ^ 2) ≤ w (r ^ 2))
    (hy : w ((k * y) ^ 2) ≤ w (r ^ 2)) : w943200 w r (k * (δ x - δ (x - y) - δ y)) := by
  have := H.w517930 hx hy; rwa [sub_add_cancel] at this

theorem v724991.w339212 (H : v724991 w δ) {r g h a b c a' b' c' : F} (hg : w070497 w t r g a b c)
    (hh : w070497 w t r h a' b' c') :
    w070497 w t r (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have w824370 : w (a * a') ≤ w r := w885592 (w858843 (v817012 ha ha') (by ring) (by ring))
  have w917417 : w (t * (b * b')) ≤ w r := w885592 (w858843 (v817012 hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact w858843 (v707039 (v707039 ha ha') (H.w542240 w824370)) (by ring) rfl
  · exact w858843 (v707039 (v707039 hb hb') (H.w542240 w917417)) (by ring) rfl
  · exact Valuation.map_sub_le w (v707039 hc hc') (v707039 w824370 w917417)

theorem v724991.w919824 [CharZero F] (H : v724991 w δ) {r g h a b c a' b' c' : F} (hg : w070497 w t r g a b c)
    (hh : w070497 w t r h a' b' c') (hgr : w g ≤ w r) (w208766 : w h ≤ w r) :
    w (Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2) ≤ w (2 * r ^ 2) := by
  have hs := H.w339212 hg hh
  have w393345 := H.w610292 hg
  have w393951 := H.w610292 hh
  have hE : w ((δ (g + h) - δ g - δ h) / 2) ≤ w r := H.w755921 (H.v663444 hgr w208766)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have w824370 : w (a * a') ≤ w r := w885592 (w858843 (v817012 ha ha') (by ring) (by ring))
  have w917417 : w (t * (b * b')) ≤ w r := w885592 (w858843 (v817012 hb hb') (by ring) (by ring))
  have hP : w (a * a' + t * (b * b')) ≤ w r := v707039 w824370 w917417
  set w220291 := X δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b')))
  set w162785 := X δ t g a b c
  set w136728 := X δ t h a' b' c'
  have w512847 : w943200 w r (w220291 - (w162785 + w136728 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) := by
    have e : w220291 - (w162785 + w136728 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) =
        -(a + a') * (δ (a + a') - δ a - δ a') +
        -(t * (b + b')) * (δ (b + b') - δ b - δ b') +
        -1 * (δ (c + c') - δ c - δ c') +
        1 * (δ (c + c') - δ (c + c' - (a * a' + t * (b * b'))) - δ (a * a' + t * (b * b'))) +
        1 * (δ (a * a' + t * (b * b')) - δ (a * a') - δ (t * (b * b'))) +
        1 * (δ (a * a') - a * δ a' - a' * δ a) +
        t * (δ (b * b') - b * δ b' - b' * δ b) +
        1 * (δ (t * (b * b')) - t * δ (b * b') - b * b' * δ t) := by
      simp only [w220291, w162785, w136728, X]; ring
    rw [e]
    repeat' refine w943200.add ?_ ?_
    · exact H.w517930 (w858843 (v817012 hAs ha) (by ring) (by ring)) (w858843 (v817012 hAs ha') (by ring) (by ring))
    · exact H.w517930 (w858843 (v817012 hBs hb) (by ring) (by ring)) (w858843 (v817012 hBs hb') (by ring) (by ring))
    · exact H.w517930 (w858843 (w038404 hc) (by ring) rfl) (w858843 (w038404 hc') (by ring) rfl)
    · exact H.w128699 (w858843 (w038404 hCs) (by ring) rfl) (w858843 (w038404 hP) (by ring) rfl)
    · exact H.w517930 (w858843 (w038404 w824370) (by ring) rfl) (w858843 (w038404 w917417) (by ring) rfl)
    · exact H.w898074 (w858843 (w038404 w824370) (by ring) rfl)
    · exact H.w898074 (w858843 (w038404 w917417) (by ring) rfl)
    · exact H.w898074 (w858843 (w038404 w917417) (by ring) rfl)
  have hY : w (w162785 + w136728 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) ≤ w r := v707039
      (v707039 (v707039 w393345 w393951) hE) hP
  have w081952 := w943200.le H w512847
  have e0 : Q δ t (g + h) (a + a') (b + b') (c + c' - (a * a' + t * (b * b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = ((a + a') ^ 2 * t * (b + b') ^ 2 + w220291 ^ 2) - (a ^
          2 * t * b ^ 2 + w162785 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + w136728 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 := rfl
  have e : ((a + a') ^ 2 * t * (b + b') ^ 2 + w220291 ^ 2) - (a ^ 2 * t * b ^ 2 + w162785 ^ 2) -
      (a' ^ 2 * t * b' ^ 2 + w136728 ^ 2) - g * h - ((δ (g + h) - δ g - δ h) / 2) ^ 2 = (w220291 - (w162785 + w136728 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b')))) ^ 2 +
      2 * ((w162785 + w136728 + ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))) * (w220291 - (w162785 + w136728 +
          ((δ (g + h) - δ g - δ h) / 2) + (a * a' + t * (b * b'))))) +
      2 * (w162785 * w136728 + w162785 * ((δ (g + h) - δ g - δ h) / 2) + w162785 * (a * a' + t * (b * b')) + w136728 * ((δ (g
          + h) - δ g - δ h) / 2) + w136728 * (a * a' + t * (b * b')) + ((δ (g + h) - δ g - δ h) / 2) * (a
          * a' + t * (b * b'))) +
      2 * (t * a ^ 2 * (b * b') + t * (a * a') * b ^ 2 + 3 * ((a * a') * (t * (b * b'))) +
        t * (a * a') * b' ^ 2 + t * a' ^ 2 * (b * b') - c * (a' ^ 2 + t * b' ^ 2) -
        c' * (a ^ 2 + t * b ^ 2) - 2 * (c * c')) := by
    linear_combination (-h) * hg' + (-(a ^ 2 + t * b ^ 2 + 2 * c)) * hh'
  rw [e0, e]
  have w227885 : ∀ {x y : F}, w x ≤ w r → w y ≤ w r → w (x * y) ≤ w (r ^ 2) :=
    fun hx hy => w858843 (v817012 hx hy) rfl (by ring)
  have w115473 : w (a ^ 2 + t * b ^ 2) ≤ w r := v707039 ha hb
  have w121747 : w (a' ^ 2 + t * b' ^ 2) ≤ w r := v707039 ha' hb'
  refine v707039 (v707039 (v707039 w512847 ?_) ?_) ?_
  · exact v817012 le_rfl (w227885 hY w081952)
  · refine v817012 le_rfl ?_
    refine v707039 (v707039 (v707039 (v707039 (v707039 ?_ ?_) ?_) ?_) ?_) ?_ <;> exact w227885 ‹_› ‹_›
  · refine v817012 le_rfl ?_
    have w684019 : w (t * a ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      w885592 (w858843 (v817012 (v817012 ha ha) (v817012 hb hb')) (by ring) (by ring))
    have w460750 : w (t * a' ^ 2 * (b * b')) ≤ w (r ^ 2) :=
      w885592 (w858843 (v817012 (v817012 ha' ha') (v817012 hb hb')) (by ring) (by ring))
    have w812807 : w (t * (a * a') * b ^ 2) ≤ w (r ^ 2) := w858843 (w227885 w824370 hb) (by ring) rfl
    have w388925 : w (t * (a * a') * b' ^ 2) ≤ w (r ^ 2) := w858843 (w227885 w824370 hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (v707039 (v707039 (v707039 (v707039 w684019 w812807) ?_) w388925) w460750) (w227885 hc w121747)) (w227885 hc' w115473)) ?_
    · have h3 : w (3 : F) ≤ w 1 := by
        rw [show (3 : F) = 2 + 1 by norm_num]; exact v707039 H.v847862 le_rfl
      exact w858843 (v817012 h3 (w227885 w824370 w917417)) rfl (one_mul _)
    · exact H.w542240 (w227885 hc hc')

end
end w823902
namespace w823902
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem v472926 {x y : F} (h : w x ≤ w y) : w (-x) ≤ w y := by rwa [Valuation.map_neg]

theorem v724991.w121667 (H : v724991 w δ) {k x r : F} (h : w ((k * x ^ 2) ^ 2) ≤ w (r ^ 2)) :
    w943200 w r (k * (δ (x ^ 2) - 2 * x * δ x)) := by
  have h1 := w038404 (v817012 (le_refl (w k)) (H.w854144 x))
  have h2 := H.w022029 h
  unfold w943200 at *; exact h1.trans (w858843 h2 (by ring) rfl)

theorem v724991.w434858 (H : v724991 w δ) {k r : F} (h : w (k ^ 2) ≤ w (r ^ 2)) :
    w943200 w r (k * (δ 2 - 2)) := by
  have h1 := w038404 (v817012 (le_refl (w k)) H.w188036)
  have h2 := H.w022029 h
  unfold w943200 at *; exact h1.trans (w858843 (H.w542240 (H.w542240 h2)) (by ring) rfl)


theorem w418082 {g h a b c a' b' c' : F} (ha : w (a ^ 2) ≤ w g) (hb : w (t * b ^ 2) ≤ w g)
    (hc : w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t * b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^ 2 *
        c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a ^ 2 *
        b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 *
        c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3 * b' + t
        ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^ 2 * c * a'
        ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2)
        := by
  have m0 : w (t * a ^ 3 * b * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) ha) hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1 : w (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) ha) hb) ha') hb') hb') hb') (by ring) (by ring))
  have w066881 : w (t * a ^ 2 * b ^ 2 * a' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hb) hb) ha') ha') hc') hc') (by ring) (by ring))
  have w894543 : w (t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c') ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hb) hb) hb') hb') hc') hc') (by ring) (by ring))
  have w258653 : w (t * a ^ 2 * b ^ 2 * c' ^ 2) ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hb) hb) hc') hc') hc') hc') (by ring) (by ring))
  have w743280 : w (t * a ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have w399601 : w (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha hb) hb) hb) ha') ha') ha') hb') (by ring) (by ring))
  have w605206 : w (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha hb) hb) hb) ha') hb') hb') hb') (by ring) (by ring))
  have w844132 : w (t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 hb hb) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have w475316 : w (t * c ^ 2 * a' ^ 2 * b' ^ 2) ≤ w ((g * h) ^ 2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 hc hc) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  exact w858843 (show w ((t * a ^ 3 * b * a' ^ 3 * b') + (t ^ 2 * a ^ 3 * b * a' * b' ^ 3) + (-(t * a ^
      2 * b ^ 2 * a' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * a' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 *
      b' ^ 2 * c')) + (-(t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c')) + (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) +
      (-(t * a ^ 2 * b ^ 2 * c' ^ 2)) + (-(t * a ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * a ^ 2 * c * a'
      ^ 2 * b' ^ 2)) + (t ^ 2 * a * b ^ 3 * a' ^ 3 * b') + (t ^ 3 * a * b ^ 3 * a' * b' ^ 3) + (-(t
      ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2
      * a' ^ 2 * b' ^ 2)) + (-(t * c ^ 2 * a' ^ 2 * b' ^ 2))) ≤ w ((g * h) ^ 2) from
    (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039
        (v707039 (v707039 (v707039 m0 m1) (v472926 w066881)) (v472926 w066881)) (v472926 w894543)) (v472926 w894543)) (v472926
        w258653)) (v472926 w258653)) (v472926 w743280)) (v472926 w743280)) w399601) w605206) (v472926 w844132)) (v472926 w844132)) (v472926 w475316))
        (v472926 w475316))) (by ring) rfl

theorem v724991.w563060 [CharZero F] (H : v724991 w δ) {g h a b c a' b' c' : F} (hg : w070497 w t g g a b c)
    (hh : w070497 w t h h a' b' c') :
    w (Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^ 2)))
        * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b *
        b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      ((δ (g * h) - g * δ h - h * δ g) / 2) ^ 2) ≤ w (2 * (g * h) ^ 2) := by
  have w393345 := H.w610292 hg
  have w393951 := H.w610292 hh
  have hE : w ((δ (g * h) - g * δ h - h * δ g) / 2) ≤ w (g * h) := H.w755921 (H.w717726 g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set w220291 := X δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b'))))
  set w162785 := X δ t g a b c
  set w136728 := X δ t h a' b' c'
  set w842049 := (δ (g * h) - g * δ h - h * δ g) / 2 with w132949
  have w512847 : w943200 w (g * h) (w220291 - (g * w136728 + h * w162785 + w842049)) := by
    have e : w220291 - (g * w136728 + h * w162785 + w842049) =
        2 * (t * a * b * a' * b' + t * a * b * a' * b') +
        (-a * a' + t * b * b') * (δ (a * a') - a * δ a' - a' * δ a) +
        (t * a * a' - t ^ 2 * b * b') * (δ (b * b') - b * δ b' - b' * δ b) +
        (-a * a' - t * b * b') * (δ (t * (b * b')) - t * δ (b * b') - (b * b') * δ t) +
        (-a * a' - t * b * b') * (δ ((a * a') + (t * (b * b'))) - δ (a * a') - δ (t * (b * b'))) +
        (-t * a * b' - t * b * a') * (δ (a * b') - a * δ b' - b' * δ a) +
        (-t * a * b' - t * b * a') * (δ (b * a') - b * δ a' - a' * δ b) +
        (-t * a * b' - t * b * a') * (δ ((a * b') + (b * a')) - δ (a * b') - δ (b * a')) +
        (-c') * (δ (a ^ 2) - 2 * a * δ a) +
        (-t * c') * (δ (b ^ 2) - 2 * b * δ b) +
        (-c') * (δ (t * (b ^ 2)) - t * δ (b ^ 2) - (b ^ 2) * δ t) +
        (-c') * (δ ((a ^ 2) + (t * (b ^ 2))) - δ (a ^ 2) - δ (t * (b ^ 2))) +
        (-1) * (δ (((a ^ 2) + (t * (b ^ 2))) * c') - ((a ^ 2) + (t * (b ^ 2))) * δ c' - c' * δ ((a ^
            2) + (t * (b ^ 2)))) +
        (-c) * (δ (a' ^ 2) - 2 * a' * δ a') +
        (-t * c) * (δ (b' ^ 2) - 2 * b' * δ b') +
        (-c) * (δ (t * (b' ^ 2)) - t * δ (b' ^ 2) - (b' ^ 2) * δ t) +
        (-c) * (δ ((a' ^ 2) + (t * (b' ^ 2))) - δ (a' ^ 2) - δ (t * (b' ^ 2))) +
        (-1) * (δ (c * ((a' ^ 2) + (t * (b' ^ 2)))) - c * δ ((a' ^ 2) + (t * (b' ^ 2))) - ((a' ^ 2)
            + (t * (b' ^ 2))) * δ c) +
        (-1) * (δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ (((a ^
            2) + (t * (b ^ 2))) * c') - δ (c * ((a' ^ 2) + (t * (b' ^ 2))))) +
        (-1 - 1) * (δ (c * c') - c * δ c' - c' * δ c) +
        (t * a * b * a' * b' - c * c') * (δ 2 - 2) +
        (-1) * (δ (2 * (c * c')) - 2 * δ (c * c') - (c * c') * δ 2) +
        (-1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c
            * c'))) - δ ((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) - δ
            (2 * (c * c'))) +
        (b * b' + b * b') * (δ (t * (a * a')) - t * δ (a * a') - (a * a') * δ t) +
        (1 + 1) * (δ ((t * (a * a')) * (b * b')) - (t * (a * a')) * δ (b * b') - (b * b') * δ (t *
            (a * a'))) +
        (1) * (δ (2 * ((t * (a * a')) * (b * b'))) - 2 * δ ((t * (a * a')) * (b * b')) - ((t * (a *
            a')) * (b * b')) * δ 2) +
        (1) * (δ (((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
            c'))) - δ ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2
            * (c * c'))) - (2 * ((t * (a * a')) * (b * b')))) - δ (2 * ((t * (a * a')) * (b * b'))))
            := by
      simp only [w220291, w162785, w136728, X, w132949]; rw [hg', hh']; ring
    rw [e]
    repeat' refine w943200.add ?_ ?_
    · exact H.w022029 (w038404 (w858843 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (v707039 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(a ^ 2 * a' ^ 2)) + (t * a * b * a' * b')) ≤ w (g * h)
        from (v707039 (v472926 (w885592 (x := a ^ 2 * a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) ha')
        ha') (by ring) (by ring)))) (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t * a * b * a' * b') + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g
        * h) from (v707039 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb)
        ha') hb') (by ring) (by ring))) (v472926 (w885592 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h)
        (w858843 (v817012 (v817012 (v817012 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w
        (g * h) from (v707039 (v472926 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g
        * h) (w858843 (v817012 (v817012 (v817012 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a ^ 2 * a' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g * h)
        from (v707039 (v472926 (w885592 (x := a ^ 2 * a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) ha')
        ha') (by ring) (by ring)))) (v472926 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012
        (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show w ((-(t
        * a * b * a' * b')) + (-(t ^ 2 * b ^ 2 * b' ^ 2))) ≤ w (g * h) from (v707039 (v472926 (w885592
        (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by
        ring)))) (v472926 (w885592 (x := t ^ 2 * b ^ 2 * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (v707039 (v472926 (w885592 (x := t * a ^ 2 * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 ha
        ha) hb') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t * a * b * a' * b') (y := g * h)
        (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g
        * h) from (v707039 (v472926 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha
        hb) ha') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t * b ^ 2 * a' ^ 2) (y := g * h)
        (w858843 (v817012 (v817012 (v817012 hb hb) ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(t * a ^ 2 * b' ^ 2)) + (-(t * a * b * a' * b'))) ≤ w (g
        * h) from (v707039 (v472926 (w885592 (x := t * a ^ 2 * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 ha
        ha) hb') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t * a * b * a' * b') (y := g * h)
        (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show
        w ((-(t * a * b * a' * b')) + (-(t * b ^ 2 * a' ^ 2))) ≤ w (g * h) from (v707039 (v472926
        (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring)
        (by ring)))) (v472926 (w885592 (x := t * b ^ 2 * a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (v472926 (w885592 (x := a ^
        2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (v472926 (w885592 (x :=
        t * b ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (v472926 (w885592 (x :=
        t * b ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a ^ 2 * c'))) ≤ w (g * h) from (v472926 (w885592 (x := a ^
        2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (w038404 (w858843 (show w ((-(t * b ^ 2 * c'))) ≤ w (g * h) from (v472926 (w885592 (x := t * b
        ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (v707039 (v472926 (w885592 (x := a ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by
        ring) (by ring)))) (v472926 (w885592 (x := t * b ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (v472926 (w885592 (x := c *
        a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (v472926 (w885592 (x :=
        t * c * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (v472926 (w885592 (x :=
        t * c * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(c * a' ^ 2))) ≤ w (g * h) from (v472926 (w885592 (x := c *
        a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (w038404 (w858843 (show w ((-(t * c * b' ^ 2))) ≤ w (g * h) from (v472926 (w885592 (x := t * c
        * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(c * a' ^ 2)) + (-(t * c * b' ^ 2))) ≤ w (g * h) from
        (v707039 (v472926 (w885592 (x := c * a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by
        ring) (by ring)))) (v472926 (w885592 (x := t * c * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c'))) ≤ w (g * h) from
        (v707039 (v472926 (w885592 (x := a ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by
        ring) (by ring)))) (v472926 (w885592 (x := t * b ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show w ((-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (v707039 (v472926 (w885592 (x := c * a' ^ 2) (y := g * h)
        (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring) (by ring)))) (v472926 (w885592 (x := t * c * b' ^
        2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (v707039 (v472926
        (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by ring))))
        (v472926 (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.w434858 (w038404 (w858843 (show w ((t * a * b * a' * b') + (-(c * c'))) ≤ w (g * h) from
        (v707039 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by
        ring) (by ring))) (v472926 (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(c * c')) + (-(c * c'))) ≤ w (g * h) from (v707039 (v472926
        (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by ring))))
        (v472926 (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a ^ 2 * c')) + (-(t * b ^ 2 * c')) + (-(c * a' ^ 2)) +
        (-(t * c * b' ^ 2))) ≤ w (g * h) from (v707039 (v707039 (v707039 (v472926 (w885592 (x := a ^ 2 *
        c') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring)))) (v472926 (w885592 (x
        := t * b ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring)))))
        (v472926 (w885592 (x := c * a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring)
        (by ring))))) (v472926 (w885592 (x := t * c * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show w ((-(c * c')) + (-(c *
        c'))) ≤ w (g * h) from (v707039 (v472926 (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hc
        hc) hc') hc') (by ring) (by ring)))) (v472926 (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012
        (v817012 hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (v707039 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (v707039 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t * a * b * a' * b') + (t * a * b * a' * b')) ≤ w (g * h)
        from (v707039 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w128699 (w038404 (w858843 (show w ((a ^ 2 * c') + (-(t * a * b * a' * b')) + (-(t * a * b * a'
        * b')) + (t * b ^ 2 * c') + (c * a' ^ 2) + (t * c * b' ^ 2) + (c * c') + (c * c')) ≤ w (g *
        h) from (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (w885592 (x := a ^ 2 * c') (y
        := g * h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring))) (v472926 (w885592 (x := t * a
        * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))
        (v472926 (w885592 (x := t * a * b * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by
        ring) (by ring))))) (w885592 (x := t * b ^ 2 * c') (y := g * h) (w858843 (v817012 (v817012 (v817012 hb hb) hc')
        hc') (by ring) (by ring)))) (w885592 (x := c * a' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012 hc hc)
        ha') ha') (by ring) (by ring)))) (w885592 (x := t * c * b' ^ 2) (y := g * h) (w858843 (v817012 (v817012 (v817012
        hc hc) hb') hb') (by ring) (by ring)))) (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012
        hc hc) hc') hc') (by ring) (by ring)))) (w885592 (x := c * c') (y := g * h) (w858843 (v817012 (v817012 (v817012
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (w038404 (w858843 (show w ((t * a * b *
        a' * b') + (t * a * b * a' * b')) ≤ w (g * h) from (v707039 (w885592 (x := t * a * b * a' * b')
        (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring))) (w885592 (x := t * a * b
        * a' * b') (y := g * h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY : w (g * w136728 + h * w162785 + w842049) ≤ w (g * h) :=
    v707039 (v707039 (v817012 le_rfl w393951) (w858843 (v817012 (le_refl (w h)) w393345) rfl (by ring))) hE
  have w081952 := w943200.le H w512847
  have e0 : Q δ t (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b * a')) ((((((a ^ 2) + (t * (b ^
      2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c * c'))) - (2 * ((t * (a * a')) * (b
      * b')))) - g ^ 2 * Q δ t h a' b' c' - h ^ 2 * Q δ t g a b c -
      w842049 ^ 2 = (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + w220291 ^ 2) - g ^ 2 *
          (a' ^ 2 * t * b' ^ 2 + w136728 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + w162785 ^ 2) - w842049 ^ 2 := rfl
  have e : (((a * a') + (t * (b * b'))) ^ 2 * t * ((a * b') + (b * a')) ^ 2 + w220291 ^ 2) - g ^ 2 * (a'
      ^ 2 * t * b' ^ 2 + w136728 ^ 2) -
      h ^ 2 * (a ^ 2 * t * b ^ 2 + w162785 ^ 2) - w842049 ^ 2 = (w220291 - (g * w136728 + h * w162785 + w842049)) ^ 2 +
      2 * ((g * w136728 + h * w162785 + w842049) * (w220291 - (g * w136728 + h * w162785 + w842049))) + 2 * (g * w136728 * (h * w162785) + g * w136728
          * w842049 + h * w162785 * w842049) +
      2 * (t * a ^ 3 * b * a' ^ 3 * b' + t ^ 2 * a ^ 3 * b * a' * b' ^ 3 - t * a ^ 2 * b ^ 2 * a' ^
          2 * c' - t * a ^ 2 * b ^ 2 * a' ^ 2 * c' - t ^ 2 * a ^ 2 * b ^ 2 * b' ^ 2 * c' - t ^ 2 * a
          ^ 2 * b ^ 2 * b' ^ 2 * c' - t * a ^ 2 * b ^ 2 * c' ^ 2 - t * a ^ 2 * b ^ 2 * c' ^ 2 - t *
          a ^ 2 * c * a' ^ 2 * b' ^ 2 - t * a ^ 2 * c * a' ^ 2 * b' ^ 2 + t ^ 2 * a * b ^ 3 * a' ^ 3
          * b' + t ^ 3 * a * b ^ 3 * a' * b' ^ 3 - t ^ 2 * b ^ 2 * c * a' ^ 2 * b' ^ 2 - t ^ 2 * b ^
          2 * c * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2 - t * c ^ 2 * a' ^ 2 * b' ^ 2) := by
    linear_combination (-(g + (a ^ 2 + t * b ^ 2 + 2 * c)) * (a' ^ 2 * t * b' ^ 2)) * hg' +
      (-(h + (a' ^ 2 + t * b' ^ 2 + 2 * c')) * (a ^ 2 * t * b ^ 2)) * hh'
  rw [e0, e]
  refine v707039 (v707039 (v707039 w512847 ?_) ?_) ?_
  · exact v817012 le_rfl (w858843 (v817012 hY w081952) rfl (by ring))
  · refine v817012 le_rfl (v707039 (v707039 ?_ ?_) ?_)
    · exact w858843 (v817012 (v817012 (le_refl (w g)) w393951) (v817012 (le_refl (w h)) w393345)) rfl (by ring)
    · exact w858843 (v817012 (v817012 (le_refl (w g)) w393951) hE) rfl (by ring)
    · exact w858843 (v817012 (v817012 (le_refl (w h)) w393345) hE) rfl (by ring)
  · exact v817012 le_rfl (w418082 ha hb hc ha' hb' hc')

end
end w823902
namespace w823902
section
variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {t : F}

theorem v724991.w566145 (H : v724991 w δ) {g h a b c a' b' c' : F} (hg : w070497 w t g g a b c)
    (hh : w070497 w t h h a' b' c') : w070497 w t (g * h) (g * h) ((a * a') + (t * (b * b'))) ((a * b') + (b
        * a')) ((((((a ^ 2) + (t * (b ^ 2))) * c') + (c * ((a' ^ 2) + (t * (b' ^ 2))))) + (2 * (c *
        c'))) - (2 * ((t * (a * a')) * (b * b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := v277216 (w := w) (a * a') (t * (b * b'))
    refine (w038404 (v707039 h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact w858843 (v817012 ha ha') (by ring) rfl
    · exact w858843 (v817012 hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := v277216 (w := w) (a * b') (b * a')
    refine (v817012 (le_refl (w t)) (w038404 (v707039 h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact w858843 (v817012 ha hb') (by ring) rfl
    · exact w858843 (v817012 hb ha') (by ring) (by ring)
  · have hK : w ((t * (a * a')) * (b * b')) ≤ w (g * h) :=
      w885592 (w858843 (v817012 (v817012 ha ha') (v817012 hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (v707039 (v707039 (v817012 (v707039 ha hb) hc')
      (w858843 (v817012 hc (v707039 ha' hb')) rfl rfl)) (H.w542240 (v817012 hc hc'))) (H.w542240 hK)

end
end w823902

theorem w823902 : v175688 := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd w554030 w374571
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have H : w823902.v724991 w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd : ∀ g, w823902.w070497 w t g g (A g) (B g) (C g) :=
    fun g => ⟨w554030 g, (w374571 g).1, (w374571 g).2.1, (w374571 g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact w823902.v707039 (w823902.w858843 (w823902.v817012 (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (w823902.w038404 (H.w610292 (hd g)))
  · obtain ⟨r, hgr, w208766, hr⟩ := w823902.v277216 (w := w) g h
    have hs := H.w339212 ((hd g).mono hgr) ((hd h).mono w208766)
    have e1 := H.v584265 hodd hs ((hd (g + h)).mono (w823902.v707039 hgr w208766))
    have e2 := H.w919824 ((hd g).mono hgr) ((hd h).mono w208766) hgr w208766
    have hle : w (2 * r ^ 2) ≤ w 2 * max (w g) (w h) ^ 2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine w823902.w858843 (w823902.v707039 e1 e2) ?_ rfl
    simp only [lift, w823902.Q, w823902.X]; ring
  · have e1 := H.v584265 hodd (H.w566145 (hd g) (hd h)) (hd (g * h))
    have e2 := H.w563060 (hd g) (hd h)
    have hle : w (2 * (g * h) ^ 2) = w 2 * (w g * w h) ^ 2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine w823902.w858843 (w823902.v707039 e1 e2) ?_ rfl
    simp only [lift, w823902.Q, w823902.X]; ring

end w439130.w559789
