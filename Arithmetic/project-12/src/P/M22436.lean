import P.M57971

namespace w439130.w208215
open w439130.w469703

namespace w265480
variable {κ : Type} [Field κ] {G : w265480 κ} {t : κ}

theorem w285968 {X y y' : κ} (hX : G.H t 4 X) (hy : G.H t 3 y) (hy' : G.H t 3 y') (e : t ^ 3 * X = t ^ 7 * y + y') :
    ∃ n1 ∈ G.C, ∃ w570428 ∈ G.C, X = n1 * t ^ 4 + w570428 := by
  have e1 : y' = t ^ 3 * (X + t ^ 4 * y) := by linear_combination -e - t ^ 7 * y * G.two
  have g1 : G.H t 7 (X + t ^ 4 * y) := (hX.add (H.v594492.pow 4 |>.mul hy)).mono (by norm_num)
  have h0 : G.H t 0 (X + t ^ 4 * y) := v193183 (n := 3) (j := 0) (w139014 3) g1 hy' e1
  have w694113 : X + (X + t ^ 4 * y) = t ^ 4 * y := by linear_combination X * G.two
  have hy0 : G.H t 0 y := v193183 (n := 4) (j := 0) (w139014 4) hy ((hX.add h0).mono (by norm_num)) w694113
  exact ⟨y, hy0.toC, X + t ^ 4 * y, h0.toC, by linear_combination -(t ^ 4 * y) * G.two⟩

theorem w618101 {r1 r2 μ y y' : κ} (hr1 : G.H t 2 r1) (w367731 : G.H t 2 r2) (w125023 : μ ∈ G.C) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (e : t ^ 3 * (μ * t ^ 2 + r1 + t ^ 2 * r2) = t ^ 7 * y + y') :
    ∃ j ∈ G.C, ∃ n1 ∈ G.C, ∃ w570428 ∈ G.C, r1 = j * t ^ 2 + w570428 ∧ r2 = n1 * t ^ 2 + (j + μ) := by
  have w315688 : G.H t 4 (μ * t ^ 2 + r1 + t ^ 2 * r2) :=
    ((((H.v337716 w125023).mul (H.v594492.pow 2)).add hr1).add ((H.v594492.pow 2).mul w367731)).mono (by norm_num)
  obtain ⟨n1, d1, w570428, d2, w417174⟩ := w285968 w315688 hy hy' e
  have e1 : r1 + w570428 = t ^ 2 * (n1 * t ^ 2 + r2 + μ) := by
    linear_combination w417174 + (w570428 - t ^ 2 * r2 - μ * t ^ 2) * G.two
  have g2 : G.H t 4 (n1 * t ^ 2 + r2 + μ) := ((((H.v337716 d1).mul (H.v594492.pow 2)).add w367731).add (H.v337716 w125023)).mono (by norm_num)
  have hj := (v193183 (n := 2) (j := 0) (w139014 2) g2 ((hr1.add (H.v337716 d2)).mono (by norm_num)) e1).toC
  exact ⟨_, hj, n1, d1, w570428, d2, by linear_combination e1 - w570428 * G.two,
    by linear_combination -(n1 * t ^ 2 + μ) * G.two⟩
end w265480

theorem w606342 (p q : ℝ) : v836415 p * v836415 q = v836415 (p + q) := by
  unfold v836415; rw [← Real.rpow_add two_pos]; congr 1; ring

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "A" => w321541 K t
local notation "T" => v594492 K t

namespace v479324
variable (C : v479324 K t)
include C

theorem w123773 {k₀ k k' : A} (c0 : w915899 k₀) (w292559 : w915899 k) (w452164 : w915899 k') :
    ∃ y y', w354531 3 y ∧ w354531 3 y' ∧ k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have w507285 := C.w507285
  have w858857 := C.w858857
  have gp := C.gp
  have w776349 := C.w776349
  have w236694 := C.w236694
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) - k * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' + C.p - k' * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.v641011

theorem w967527 {k₀ k k' : A} (c0 : w915899 k₀) (w292559 : w915899 k) (w452164 : w915899 k') :
    ∃ y y', w354531 3 y ∧ w354531 3 y' ∧ k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y') =
      -((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z)) := by
  have w507285 := C.w507285
  have w858857 := C.w858857
  have gp := C.gp
  have w776349 := C.w776349
  have w236694 := C.w236694
  refine ⟨-(C.z * (T * C.x' - C.x * C.t')) + T * C.p - (k + 1) * T * (C.p - k₀ * C.x * C.z),
    C.x * C.z' - (k' - 1) * (C.p - k₀ * C.x * C.z), by gg, by gg, ?_⟩
  linear_combination C.v641011 + k₀ * C.x * C.z * C.eq

theorem v670591 (k₀ k k' : A) (h1 : o153732 (C.z ^ 8 - k * T ^ 8 - k') ≤ v836415 (7 / 4)) (h2 : o153732 (C.p - k₀ * C.x * C.z) ≤ v836415 (3 / 2)) :
    o153732 (-((C.z ^ 8 - k * T ^ 8 - k') * (C.p - k₀ * C.x * C.z))) ≤ v836415 (13 / 4) := by
  rw [w534527]
  calc _ ≤ _ := w922447 _ _
    _ ≤ v836415 (7 / 4) * v836415 (3 / 2) := mul_le_mul h1 h2 (w267802 _) (w833992 _).le
    _ = v836415 (13 / 4) := by rw [w606342]; norm_num

theorem v527420 {k₀ k k' : A} (c0 : w915899 k₀) (w292559 : w915899 k) (w452164 : w915899 k')
    (h1 : o153732 (C.z ^ 8 - k * T ^ 8 - k') ≤ v836415 (7 / 4)) (h2 : o153732 (C.p - k₀ * C.x * C.z) ≤ v836415 (3 / 2)) :
    (∃ y y', w354531 3 y ∧ w354531 3 y' ∧ o153732 (k₀ * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ v836415 (13 / 4)) ∧
    ∃ y y', w354531 3 y ∧ w354531 3 y' ∧ o153732 (k₀ * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ v836415 (13 / 4) := by
  obtain ⟨y, y', g, g', e⟩ := C.w123773 c0 w292559 w452164
  obtain ⟨u, u', f, f', e'⟩ := C.w967527 c0 w292559 w452164
  exact ⟨⟨y, y', g, g', by rw [e]; exact C.v670591 k₀ k k' h1 h2⟩, u, u', f, f', by rw [e']; exact C.v670591 k₀ k k' h1 h2⟩
end v479324

end w439130.w208215
