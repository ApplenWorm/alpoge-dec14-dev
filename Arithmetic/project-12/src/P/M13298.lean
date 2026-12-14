import P.M04188

namespace w439130.w208215
open w439130.w469703

namespace w265480
variable {κ : Type} [Field κ] {G : w265480 κ} {t S x : κ} {k : ℕ}

theorem w419852 (a : Γ) : max 1 (a ^ 2) = max 1 a ^ 2 := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, max_eq_left (pow_le_one' h 2), one_pow]
  · rw [max_eq_right h, max_eq_right (one_le_pow_of_one_le' h 2)]

theorem w519963 (hS : S ^ 2 = t) : G.H t k x ↔ G.H S (2 * k) x := by
  have e : ∀ d, max 1 (G.v d t) ^ k = max 1 (G.v d S) ^ (2 * k) := fun d => by
    rw [← hS, map_pow, w419852, pow_mul]
  exact ⟨fun h d => by rw [← e d]; exact h d, fun h d => by rw [e d]; exact h d⟩

theorem w593953 (ht : t ∉ G.C) (hS : S ^ 2 = t) : S ∉ G.C := fun h => ht (by rw [← hS]; exact G.C.pow_mem h 2)

theorem w969883 (ht : t ∉ G.C) (hS : S ^ 2 = t) {g α β : κ} (hα : G.H t 1 α) (hβ : G.H t 1 β)
    (e : g ^ 2 = t ^ 3 * α + β) :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ α = ν ^ 2 ∧ β = ν' ^ 2 ∧ g = S ^ 3 * ν + ν' :=
  split (w593953 ht hS) ((w519963 hS).1 hα) ((w519963 hS).1 hβ) (by rw [e, ← hS]; ring)

theorem w040228 (ht : t ∉ G.C) (hS : S ^ 2 = t) {q m y y' : κ} (hq : G.H t 2 q) (hm : m ∈ G.C)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : (q + m * t) ^ 4 * t = t ^ 7 * y + y') :
    ∃ ν ν', G.H S 1 ν ∧ G.H S 1 ν' ∧ q = m * t + S ^ 3 * ν + ν' := by
  have hg : G.H t 2 (q + m * t) := (hq.add ((H.v337716 hm).mul H.v594492)).mono (by norm_num)
  obtain ⟨α, β, hα, hβ, -, -, e1⟩ := w079641 ht hg hy hy' e
  obtain ⟨ν, ν', h1, h2, -, -, e2⟩ := w969883 ht hS hα hβ e1
  exact ⟨ν, ν', h1, h2, by linear_combination e2 - m * t * G.two⟩

theorem w424931 (hS : S ^ 2 = t) {q₁ q₂ m1 w066881 a1 w747348 a2 w583709 w090496 Y w007744 : κ} (h1 : G.H S 1 a1) (w860464 : G.H S 1 w747348)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 w583709) (c1 : m1 ∈ G.C) (c2 : w066881 ∈ G.C) (w930378 : w090496 ∈ G.C)
    (hY : G.H t 3 Y) (hY' : G.H t 3 w007744)
    (e1 : q₁ = m1 * S ^ 2 + S ^ 3 * a1 + w747348) (e2 : q₂ = w066881 * S ^ 2 + S ^ 3 * a2 + w583709)
    (e : t * (w090496 * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + w007744) :
    ∃ n1 ∈ G.C, ∃ w570428 ∈ G.C, w090496 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + w747348 + w066881 * S ^ 6 + S ^ 7 * a2 + S ^ 4 * w583709 +
      S ^ 4 * w747348 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + w570428 := by
  have w188252 : G.H S 6 Y := (w519963 hS).1 hY
  have w832751 : G.H S 6 w007744 := (w519963 hS).1 hY'
  subst hS e1 e2
  obtain ⟨P, hP⟩ : ∃ P, P = w090496 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + w747348 + w066881 * S ^ 6 + S ^ 7 * a2 + S ^ 4 * w583709 +
      S ^ 4 * w747348 ^ 2 + S ^ 2 * a2 ^ 2 := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = Y + m1 ^ 2 + S ^ 2 * a1 ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = w007744 + w066881 ^ 2 * S ^ 6 + S ^ 2 * w583709 ^ 2 := ⟨_, rfl⟩
  have w974970 : G.H S 8 P := by rw [hP]; hh
  have w395157 : G.H S 6 U := by rw [hU]; hh
  have w769639 : G.H S 6 V := by rw [hV]; hh
  have key : S ^ 14 * U = S ^ 6 * P + V := by
    rw [hU, hV, hP]
    linear_combination -e + (S ^ 16 * a1 ^ 2 + S ^ 15 * a1 * m1 + S ^ 14 * m1 ^ 2 + S ^ 13 * a1 * w747348 + S ^ 12 * w747348 * m1 + S ^ 7 * a2 * w066881 + S ^ 5 * a2 * w583709 + S ^ 4 * w583709 * w066881 - w007744) * G.two
  have hn1 : U ∈ G.C := (v193183 (n := 14) (j := 0) (w139014 14) w395157 (by hh) key.symm).toC
  have w951878 : V = S ^ 6 * (P + S ^ 8 * U) := by linear_combination -key - S ^ 6 * P * G.two
  have w045403 : G.H S 8 (P + S ^ 8 * U) := (w974970.add ((H.v594492.pow 8).mul (H.v337716 hn1))).mono (by norm_num)
  have hn2 : P + S ^ 8 * U ∈ G.C := (v193183 (n := 6) (j := 0) (w139014 6) w045403 w769639 w951878).toC
  exact ⟨U, hn1, P + S ^ 8 * U, hn2, by rw [← hP]; linear_combination -(U * S ^ 8) * G.two⟩

theorem w308158 (ht : S ∉ G.C) {m1 w066881 a1 w747348 a2 w583709 w090496 n1 w570428 : κ} (h1 : G.H S 1 a1) (w860464 : G.H S 1 w747348)
    (h2 : G.H S 1 a2) (h2' : G.H S 1 w583709) (c1 : m1 ∈ G.C) (c2 : w066881 ∈ G.C) (w930378 : w090496 ∈ G.C)
    (d1 : n1 ∈ G.C) (d2 : w570428 ∈ G.C)
    (e : w090496 * S ^ 4 + m1 * S ^ 2 + S ^ 3 * a1 + w747348 + w066881 * S ^ 6 + S ^ 7 * a2 + S ^ 4 * w583709 +
      S ^ 4 * w747348 ^ 2 + S ^ 2 * a2 ^ 2 = n1 * S ^ 8 + w570428) :
    w747348 = w570428 ∧ a2 = n1 * S ∧ m1 = 0 ∧ w066881 = 0 ∧ ∃ j ∈ G.C, a1 = j * S ∧ w583709 = j + w090496 + n1 ^ 2 + w570428 ^ 2 := by
  have two := G.two
  obtain ⟨R, hR⟩ : ∃ R, R = w090496 * S ^ 2 + m1 + S * a1 + w066881 * S ^ 4 + S ^ 5 * a2 + S ^ 2 * w583709 + S ^ 2 * w747348 ^ 2 +
      a2 ^ 2 + n1 * S ^ 6 := ⟨_, rfl⟩
  have w011638 : G.H S 6 R := by rw [hR]; hh
  have w316332 : w747348 + w570428 = S ^ 2 * R := by rw [hR]; linear_combination -e + (w747348 - n1 * S ^ 8) * two
  have gb : G.H S 1 (w747348 + w570428) := by hh
  have w669257 := v665726 ht (w139014 2) w011638 gb w316332 (by norm_num)
  have hb1 : w747348 = w570428 := by linear_combination w316332 + S ^ 2 * w669257 - w570428 * two
  have w651116 : w090496 * S ^ 2 + m1 + S * a1 + w066881 * S ^ 4 + S ^ 5 * a2 + S ^ 2 * w583709 + S ^ 2 * w570428 ^ 2 + a2 ^ 2 +
      n1 * S ^ 6 = 0 := by rw [← hb1, ← hR]; exact w669257
  obtain ⟨g, hg⟩ : ∃ g, g = a2 + n1 * S := ⟨_, rfl⟩
  have w805138 : G.H S 1 g := by rw [hg]; hh
  have e2 : w090496 * S ^ 2 + m1 + S * a1 + w066881 * S ^ 4 + S ^ 2 * w583709 + S ^ 2 * w570428 ^ 2 + g ^ 2 + n1 ^ 2 * S ^ 2 =
      S ^ 5 * g := by
    rw [hg]; linear_combination w651116 + (a2 * n1 * S + n1 ^ 2 * S ^ 2 - S ^ 5 * a2 - n1 * S ^ 6) * two
  have w473798 : G.H S 4 (w090496 * S ^ 2 + m1 + S * a1 + w066881 * S ^ 4 + S ^ 2 * w583709 + S ^ 2 * w570428 ^ 2 + g ^ 2 +
      n1 ^ 2 * S ^ 2) := by hh
  have w586492 := v665726 ht (w139014 5) w805138 w473798 e2 (by norm_num)
  have w158765 : a2 = n1 * S := by linear_combination -hg + w586492 - n1 * S * two
  have w862728 : w090496 * S ^ 2 + m1 + S * a1 + w066881 * S ^ 4 + S ^ 2 * w583709 + S ^ 2 * w570428 ^ 2 + n1 ^ 2 * S ^ 2 = 0 := by
    linear_combination e2 + (S ^ 5 - g) * w586492
  obtain ⟨X, hX⟩ : ∃ X, X = a1 + w066881 * S ^ 3 + S * (w090496 + w583709 + w570428 ^ 2 + n1 ^ 2) := ⟨_, rfl⟩
  have w315688 : G.H S 4 X := by rw [hX]; hh
  have w694113 : m1 = S * X := by
    rw [hX]; linear_combination w862728 - (S * a1 + w066881 * S ^ 4 + S ^ 2 * (w090496 + w583709 + w570428 ^ 2 + n1 ^ 2)) * two
  obtain ⟨hm1, w214124⟩ := zero' ht c1 w315688 w694113
  obtain ⟨Z, w675658⟩ : ∃ Z, Z = w066881 * S ^ 2 + w090496 + w583709 + w570428 ^ 2 + n1 ^ 2 := ⟨_, rfl⟩
  have w180953 : G.H S 2 Z := by rw [w675658]; hh
  have eZ : a1 = S ^ 1 * Z := by
    rw [w675658]; linear_combination w214124 - hX - (w066881 * S ^ 3 + S * (w090496 + w583709 + w570428 ^ 2 + n1 ^ 2)) * two
  have w512847 : Z ∈ G.C := (v193183 (n := 1) (j := 0) (w139014 1) w180953 h1 eZ).toC
  have w638097 : Z + w090496 + w583709 + w570428 ^ 2 + n1 ^ 2 = S ^ 2 * w066881 := by
    linear_combination w675658 + (w090496 + w583709 + w570428 ^ 2 + n1 ^ 2) * two
  have w327204 : G.H S 1 (Z + w090496 + w583709 + w570428 ^ 2 + n1 ^ 2) :=
    ((((H.v337716 w512847).add (H.v337716 w930378)).add h2').add ((H.v337716 d2).pow 2) |>.add ((H.v337716 d1).pow 2)).mono (by norm_num)
  have w304552 := v665726 ht (w139014 2) (H.v337716 c2) w327204 w638097 (by norm_num)
  exact ⟨hb1, w158765, hm1, w304552, Z, w512847, by linear_combination eZ,
    by linear_combination -w675658 - S ^ 2 * w304552 - (w090496 + n1 ^ 2 + w570428 ^ 2) * two⟩

theorem w082445 (ht : t ∉ G.C) (hS : S ^ 2 = t) {q₁ q₂ m1 w066881 w090496 y₁ w206125 y₂ y₂' Y w007744 : κ}
    (hq₁ : G.H t 2 q₁) (hq₂ : G.H t 2 q₂) (c1 : m1 ∈ G.C) (c2 : w066881 ∈ G.C) (w930378 : w090496 ∈ G.C)
    (g₁ : G.H t 3 y₁) (g₁' : G.H t 3 w206125) (g₂ : G.H t 3 y₂) (g₂' : G.H t 3 y₂') (hY : G.H t 3 Y) (hY' : G.H t 3 w007744)
    (b₁ : (q₁ + m1 * t) ^ 4 * t = t ^ 7 * y₁ + w206125) (b₂ : (q₂ + w066881 * t) ^ 4 * t = t ^ 7 * y₂ + y₂')
    (e : t * (w090496 * t ^ 4 + t ^ 2 * q₁ + t ^ 4 * q₂ + t ^ 4 * q₁ ^ 2 + q₂ ^ 2) = t ^ 7 * Y + w007744) :
    ∃ j ∈ G.C, ∃ j' ∈ G.C, ∃ n1 ∈ G.C, ∃ w570428 ∈ G.C, q₁ = j * t ^ 2 + w570428 ∧ q₂ = n1 * t ^ 2 + j' := by
  obtain ⟨a1, w747348, h1, w860464, e1⟩ := w040228 ht hS hq₁ c1 g₁ g₁' b₁
  obtain ⟨a2, w583709, h2, h2', e2⟩ := w040228 ht hS hq₂ c2 g₂ g₂' b₂
  rw [← hS] at e1 e2
  obtain ⟨n1, d1, w570428, d2, E⟩ := w424931 hS h1 w860464 h2 h2' c1 c2 w930378 hY hY' e1 e2 e
  obtain ⟨hb1, w158765, hm1, w304552, j, hj, w350689, hb2⟩ := w308158 (w593953 ht hS) h1 w860464 h2 h2' c1 c2 w930378 d1 d2 E
  refine ⟨j, hj, j + w090496 + n1 ^ 2 + w570428 ^ 2, ?_, n1, d1, w570428, d2, ?_, ?_⟩
  · exact G.C.add_mem (G.C.add_mem (G.C.add_mem hj w930378) (G.C.pow_mem d1 2)) (G.C.pow_mem d2 2)
  · rw [e1, ← hS, hm1, w350689, hb1]; ring
  · rw [e2, ← hS, w304552, w158765, hb2]; ring
end w265480

end w439130.w208215
