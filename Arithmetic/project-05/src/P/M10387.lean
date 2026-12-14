import P.M51804

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119 w439130.E.w980052

namespace w993966

theorem w922500 (q t : ℕ) :
    v692232.w697493 q ≤ w596753 q t ∧ w265872 q t ≤ w596753 q t ∧ 20 ≤ w596753 q t := by
  have hs : v692232.w697493 q = 7 * q + 40 := by
    simp only [v692232.w697493, v692232.w606390, v692232.w030278, v692232.w521774]; ring
  have hl : w596753 q t = 6 * (t + 1) * (q + 1) * (v692232.w697493 q + 1) := rfl
  rw [hl, w265872, hs]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (q * t), Nat.zero_le t, Nat.zero_le q]

end w993966

theorem w739305 : w993966 := by
  intro d q t _ hm hκ
  obtain ⟨w721173, w573582, w746835⟩ := w993966.w922500 q t
  have e : w131092 d q t = w336478 d q (w265872 q t) (v692232.w697493 q) (w596753 q t) (w697623 q t)
      (w341637 q t) := rfl
  have w445233 : w413758 d q t = d + q + w596753 q t := rfl
  rw [e]
  generalize w413758 d q t = y at hm hκ w445233 ⊢
  generalize w341637 q t = κ at hκ ⊢
  generalize w697623 q t = m at hm ⊢
  generalize w596753 q t = l at w721173 w573582 w746835 w445233 ⊢
  generalize w265872 q t = r at w573582 ⊢
  generalize v692232.w697493 q = s at w721173 ⊢
  have hy : 20 ≤ y := by omega
  have n₀ := @w049637 0 y hy
  have n := @w049637 1 y hy
  have Y : w098372 0 y 0 y := w397003 Nat.lt_two_pow_self.le
  have L : w098372 0 y 0 l := Y.v558824 (by omega)
  have D : w098372 0 y 0 d := Y.v558824 (by omega)
  have Q : w098372 0 y 0 q := Y.v558824 (by omega)
  have S : w098372 0 y 0 s := Y.v558824 (by omega)
  have R : w098372 0 y 0 r := Y.v558824 (by omega)
  have M : w098372 0 y 6 m := w397003 (by omega)
  have w064955 := M.add (n₀ 1)
  have T := (n₀ 8).mul (w064955.pow 2)
  have K' := ((n₀ 4).mul Q).mul w064955
  have C := w064955.mul (((n₀ 2).mul T).mul (L.add S))
  have G : w098372 0 y 14 (w798814 s l m) :=
    ((T.mul L).v558824 (Nat.mul_le_mul_left _ (Nat.sub_le _ _))).mono (by decide)
  have A : w098372 0 y 16 (w701306 q s l m) := (K'.mul G).mono (by decide)
  have E : w098372 1 y 42 (w701306 q s l m + κ + 1) := by
    have E' : w098372 1 y 42 (w701306 q s l m + (κ + 1)) := (A.up.add hκ).mono (by decide)
    rwa [← add_assoc] at E'
  have P : w098372 1 y 44 (w318563 d q s l m κ (d + 1)) :=
    ((((n 8).mul D.up).v994885 (D.add (n₀ 1))).mul E).mono (by decide)
  have Z : w098372 0 y 22 (w182598 q m + w839360 s l m + w701306 q s l m) := ((K'.add C).add A).mono (by decide)
  have F := ((((n 100).mul D.up).mul Q.up).mul (R.up.pow 4)).mul (Z.up.add P)
  exact F.mono (by decide)

end w439130.v262029.w451509.w139836.w042895
