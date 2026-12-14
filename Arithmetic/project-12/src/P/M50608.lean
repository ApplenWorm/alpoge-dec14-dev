import P.M36865
import P.M15062

noncomputable section
namespace w439130.w208215
open w439130.w469703

theorem w865425 {B : Type} [CommRing B] {w p q k l r s a c t X Y D : B} (h2 : w ^ 8 = 2)
    (ha : a ^ 2 + k * t ^ 2 - w ^ 2 * p * c = w ^ 14 * r) (hc : c ^ 2 + l - w ^ 2 * q * (a * t) = w ^ 14 * s)
    (e : a ^ 8 + 1 = t ^ 8 + c ^ 8) (hX : X = p ^ 4 - l ^ 2) (hY : Y = q ^ 4 - k ^ 2) (hD : D = k * p ^ 2 - l * q ^ 2) :
    ∃ W₁ W₂ W₃ w921259, -(k ^ 4 + 1 + w ^ 8 * k ^ 2 * Y) * t ^ 8 + (l ^ 4 + 1 + w ^ 8 * l ^ 2 * X) +
      -(w ^ 12 * (3 * k * l + p ^ 2 * q ^ 2) * D) * t ^ 4 + -(q * (w ^ 14 * (p ^ 2 * Y - w ^ 8 * k * D))) * (a * t ^ 5) +
      w ^ 18 * k * p * Y * (c * t ^ 6) + -(w ^ 18 * l * q * X) * (a * t) +
      p * (w ^ 14 * (q ^ 2 * X + w ^ 8 * l * D)) * (c * t ^ 2) + -(p * q * (w ^ 24 * D)) * (a * c * t ^ 3) =
      -(w ^ 26 * (Y * W₁ + X * W₂) + w ^ 34 * D * W₃ + w ^ 36 * w921259) := by
  subst hX hY hD
  refine ⟨-c*p*r*t^4*w^6 + k*r*t^6*w^4 - p^2*s*t^4, a*q*s*t*w^6 - l*s*w^4 + q^2*r*t^2, k*s*t^4 + l*r*t^2,
    3*k^2*r^2*t^4 - 3*l^2*s^2 + p*(3*c*l*q^2*s*t^2 + p*(-3*a*k*q*r*t^3 + p*(-c*k*s*t^2 - c*l*r +
      p*s^2))) + q^3*(a*k*s*t^5 + a*l*r*t^3 - q*r^2*t^4) + w^2*(p*(a*c*p^2*q*r*t - a*c*q^3*s*t^3) +
      w^2*(p*(c*k^2*r*t^4 - 3*l*p*r^2) + q*(-a*l^2*s*t + 3*k*q*s^2*t^4) + w^2*(-k*l*q^2*s*t^4 +
      p*(-3*c*q^2*s^2*t^2 + p*(3*a*q*r^2*t + k*l*r*t^2)) + w^4*(3*a*l*q*s^2*t - 3*c*k*p*r^2*t^2 +
      w^2*(-3*k*p^2*r*s*t^2 + 3*l*q^2*r*s*t^2 + w^2*(-a*q^3*r*s*t^3 + c*p^3*r*s + w^4*(3*p^2*r^2*s -
      3*q^2*r*s^2*t^2 + w^2*(r^4 - s^4 + w^2*(-k*r^3*t^2 + l*s^3 + w^2*(-a*q*s^3*t + c*p*r^3)))))))))), ?_⟩
  have h1 := w889322.w527469 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  have h3 := w889322.w744204 (a := a) (c := c) (A := -k * t ^ 2 + w ^ 14 * r) (B := -l + w ^ 14 * s) (x := w ^ 2 * p)
    (y := w ^ 2 * q) (b := t) (d := 1) (by linear_combination ha) (by linear_combination hc)
  linear_combination e - h1 + h3 - (-k^4*t^8 + l^4 + w^2*(-2*a*l^3*q*t + 2*c*k^3*p*t^6 + w^2*(3*k^2*l*p^2*t^4 - 3*k*l^2*q^2*t^4 +
      w^2*(2*a*k*l*q^3*t^5 + p*(3*c*l^2*q^2*t^2 + p*(-3*a*k^2*q*t^5 - 2*c*k*l*p*t^2)) + w^2*(p*(2*a*c*k*p^2*q*t^3 -
      2*a*c*l*q^3*t^3) + w^2*(-a*l^3*q*t + p*(a*l*p^3*q*t + c*k^3*t^6 - c*k*q^4*t^6) + w^4*(a*k*l*q^3*t^5 +
      2*k^3*r*t^6 - 2*l^3*s + p*(c*l^2*q^2*t^2 + p*(-a*k^2*q*t^5 - c*k*l*p*t^2)) + w^2*(6*a*l^2*q*s*t +
      p*(a*c*k*p^2*q*t^3 - a*c*l*q^3*t^3 - 6*c*k^2*r*t^4) + w^2*(p^2*(-3*k^2*s*t^4 - 6*k*l*r*t^2) +
      q^2*(6*k*l*s*t^4 + 3*l^2*r*t^2) + w^2*(p*(-6*c*l*q^2*s*t^2 + p*(6*a*k*q*r*t^3 + p*(2*c*k*s*t^2 +
      2*c*l*r))) + q^3*(-2*a*k*s*t^5 - 2*a*l*r*t^3) + w^2*(k^3*r*t^6 - k*q^4*r*t^6 - l^3*s + p*(2*a*c*q^3*s*t^3 +
      p^2*(-2*a*c*q*r*t + l*p*s)) + w^2*(3*a*l^2*q*s*t + p*(-a*p^3*q*s*t - 3*c*k^2*r*t^4 + c*q^4*r*t^4) +
      w^2*(p^2*(-k^2*s*t^4 - 3*k*l*r*t^2) + q^2*(3*k*l*s*t^4 + l^2*r*t^2) + w^2*(-3*k^2*r^2*t^4 +
      3*l^2*s^2 + p*(-3*c*l*q^2*s*t^2 + p*(3*a*k*q*r*t^3 + p*(c*k*s*t^2 + c*l*r))) + q^3*(-a*k*s*t^5 -
      a*l*r*t^3) + w^2*(-6*a*l*q*s^2*t + p*(-a*c*p^2*q*r*t + a*c*q^3*s*t^3 + 6*c*k*r^2*t^2) +
      w^2*(p*(-c*k^2*r*t^4 + p*r*(6*k*s*t^2 + 3*l*r)) + q*(a*l^2*s*t + q*(-3*k*s^2*t^4 - 6*l*r*s*t^2)) +
      w^2*(p*(3*c*q^2*s^2*t^2 + p*(-3*a*q*r^2*t - 2*c*p*r*s - k*l*r*t^2)) + q^2*(2*a*q*r*s*t^3 +
      k*l*s*t^4) + w^4*(-3*a*l*q*s^2*t + 3*c*k*p*r^2*t^2 + w^2*(3*k*p^2*r*s*t^2 - 3*l*q^2*r*s*t^2 +
      w^2*(a*q^3*r*s*t^3 - c*p^3*r*s + 2*k*r^3*t^2 - 2*l*s^3 + w^2*(2*a*q*s^3*t - 2*c*p*r^3 +
      w^2*(-3*p^2*r^2*s + 3*q^2*r*s^2*t^2 + w^4*(k*r^3*t^2 - l*s^3 + w^2*(a*q*s^3*t - c*p*r^3)))))))))))))))))))))))) * h2
theorem w265480.w460753 {κ : Type} [Field κ] {G : w265480 κ} {t : κ} (ht : t ∉ G.C) (L : List κ) (h : ∀ x ∈ L, x ∈ G.C) :
    G.H t L.length (L.foldr (fun c x => c + t * x) 0) ∧ (L.foldr (fun c x => c + t * x) 0 = 0 → ∀ x ∈ L, x = 0) := by
  induction L with
  | nil => exact ⟨w265480.H.v337716 (zero_mem _), fun _ _ h => nomatch h⟩
  | cons c L ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h1, h3⟩ := ih h.2
    refine ⟨((w265480.H.v337716 h.1).add (w265480.H.v594492.mul h1)).mono (by simp [add_comm]), fun e => ?_⟩
    rw [List.foldr_cons] at e
    obtain ⟨w747348, w583709⟩ := w265480.zero' ht h.1 h1 (by c2 G.two, e)
    exact List.forall_mem_cons.2 ⟨w747348, h3 w583709⟩

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [w972389 K t]
local notation "T" => v594492 K t
theorem w915899.w741303 {c f g : w321541 K t} (h : w915899 c) (h0 : c ≠ 0) (a : o153732 (c * f) ≤ o153732 (c * g)) : o153732 f ≤ o153732 g :=
  le_of_not_gt fun b => a.not_gt (h.up h0 b)
theorem w915899.w968797 {c f g : w321541 K t} (h : w915899 c) (a : o153732 f ≤ o153732 g) : o153732 (c * f) ≤ o153732 (c * g) := by
  rw [h.w922447, h.w922447]; exact mul_le_mul_of_nonneg_left a (w267802 _)
theorem w915899.v482476 {c : w321541 K t} (h : w915899 c) (h1 : o153732 c = 1) (g : w321541 K t) : o153732 (c * g) = o153732 g := by rw [h.w922447, h1, one_mul]
theorem v479324.w222408 (C : v479324 K t) {μ a b ρ w421463 c0 w905775 w330657 w640571 x1 w020316 xz : w321541 K t} (w125023 : w915899 μ) (w310890 : μ ≠ 0) (hμ : o153732 μ < 1)
    (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b) (ha : o153732 (a - (1 + T)) < 1) (hb : o153732 (b - (1 + T)) < 1)
    (w376869 : w915899 w421463) (h0 : w915899 c0) (h4 : w915899 w905775) (h5 : w915899 w330657) (w911673 : w915899 w640571) (h1 : w915899 x1) (h2 : w915899 w020316) (h3 : w915899 xz)
    (h : o153732 (w421463 * T ^ 8 + c0 + w905775 * T ^ 4 + w330657 * (C.x * T ^ 5) + w640571 * (C.z * T ^ 6) + x1 * (C.x * T) +
      w020316 * (C.z * T ^ 2) + xz * (C.x * C.z * T ^ 3)) ≤ o153732 (μ * ρ)) :
    o153732 w421463 ≤ o153732 ρ ∧ o153732 c0 ≤ o153732 ρ ∧ o153732 w330657 ≤ o153732 ρ ∧ o153732 w020316 ≤ o153732 ρ ∧ o153732 xz ≤ o153732 ρ := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have all : ∀ {P : Fin 8 → Prop}, P 0 → P 1 → P 2 → P 3 → P 4 → P 5 → P 6 → P 7 → ∀ i, P i :=
    fun a0 a1 a2 a3 w560602 w531508 w142267 a7 i => by
      fin_cases i
      exacts [a0, a1, a2, a3, w560602, w531508, w142267, a7]
  have key := fun i => (w912651 R ![T ^ 8, 1, T ^ 4, C.z * T ^ 6, C.z * T ^ 2, (b - a * T) * T ^ 5, (b - a * T) * T,
    (a * T + b + μ * a * b) * T ^ 3] R.root (fun y m e => by
      rw [Fin.sum_univ_eight] at e
      have e' : y 0 * R.ρ _ (T ^ 8) + y 1 * R.ρ _ 1 + y 2 * R.ρ _ (T ^ 4) + y 3 * R.ρ _ (C.z * T ^ 6) +
        y 4 * R.ρ _ (C.z * T ^ 2) + y 5 * R.ρ _ ((b - a * T) * T ^ 5) + y 6 * R.ρ _ ((b - a * T) * T) +
        y 7 * R.ρ _ ((a * T + b + μ * a * b) * T ^ 3) = 0 := e
      have a1 := R.z ha R.root
      have a2 := R.z hb R.root
      rw [hz] at e'
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at e' a1 a2
      rw [R.z hμ, sub_eq_zero.1 a1, sub_eq_zero.1 a2] at e'
      have w747348 := (w265480.w460753 (R.w225942 R.root) [y 1, y 6, y 4, y 6 + y 7, y 2, y 5 + y 7, y 3, y 5, y 0] (by
        simp only [List.forall_mem_cons]
        exact ⟨m 1, m 6, m 4, add_mem (m 6) (m 7), m 2, add_mem (m 5) (m 7), m 3, m 5, m 0, fun _ h => nomatch h⟩)).2 (by
        simp only [List.foldr]
        c2 (R.G R.root).two, e')
      simp only [List.forall_mem_cons] at w747348
      obtain ⟨w747348, w355749, w810668, w331617, w583709, -, w462446, w623347, w277002, -⟩ := w747348
      exact all w277002 w747348 w583709 w462446 w810668 w623347 w355749 (by rwa [w355749, zero_add] at w331617))
    ![w421463, c0, w905775 + xz, w640571 + w330657, w020316 + x1, μ * w330657, μ * x1, μ * xz]
    (all w376869 h0 (h4.add h3) (w911673.add h5) (h2.add h1) (w125023.mul h5) (w125023.mul h1) (w125023.mul h3)) i).trans
    ((congrArg o153732 (by
      rw [Fin.sum_univ_eight]
      show w421463 * T ^ 8 + c0 * 1 + (w905775 + xz) * T ^ 4 + (w640571 + w330657) * (C.z * T ^ 6) + (w020316 + x1) * (C.z * T ^ 2) +
        μ * w330657 * ((b - a * T) * T ^ 5) + μ * x1 * ((b - a * T) * T) + μ * xz * ((a * T + b + μ * a * b) * T ^ 3) = _
      rw [hx, hz]; ring)).trans_le h)
  have w824431 : o153732 (w020316 + x1) ≤ o153732 (μ * ρ) := key 4
  exact ⟨(key 0).trans (w553154 _ _), (key 1).trans (w553154 _ _), w125023.w741303 w310890 (key 5),
    (congrArg o153732 (by ring)).trans_le (w761099 (w824431.trans (w553154 _ _)) (w125023.w741303 w310890 (key 6))), w125023.w741303 w310890 (key 7)⟩
theorem w841412 {c : w321541 K t} {n : ℕ} (hn : n ≠ 0) (h : c ^ n = 1) : o153732 c = 1 :=
  (pow_eq_one_iff_of_nonneg (w267802 c) hn).1 (by rw [← w627039, h, w276962])
theorem v479324.w164789 (C : v479324 K t) {u c r : w321541 K t} (w144888 : w915899 u) (cc : w915899 c) (h1 : o153732 c = 1)
    (h : o153732 (u ^ 2 - c ^ 2) ≤ o153732 (2 * r)) : ∃ d, w915899 d ∧ d ^ 2 = c ^ 2 ∧ o153732 (u - d) ≤ o153732 r := by
  have key : ∀ d, w915899 d → d ^ 2 = c ^ 2 → o153732 (2 : w321541 K t) ≤ o153732 (u + d) → o153732 (u - d) ≤ o153732 r := fun d cd e b => by
    rw [← e, show u ^ 2 - d ^ 2 = (u + d) * (u - d) by ring, (w144888.add cd).w922447, (w915899.v284890 2).w922447] at h
    exact le_of_mul_le_mul_left ((mul_le_mul_of_nonneg_right b (w267802 _)).trans h) (w949011 C.w185156)
  rcases le_or_gt (o153732 (2 : w321541 K t)) (o153732 (u + c)) with b | b
  · exact ⟨c, cc, rfl, key c cc rfl b⟩
  · refine ⟨-c, cc.v480196, neg_sq c, key _ cc.v480196 (neg_sq c) (le_of_not_gt fun b' => ?_)⟩
    have := w376164 b b'
    rw [show u + c - (u + -c) = c * 2 by ring, cc.v482476 h1] at this
    exact this.false
variable [IsAlgClosed K]
theorem v479324.zeta (C : v479324 K t) {w k : w321541 K t} (h2 : w ^ 8 = 2) (w292559 : w915899 k) (h : o153732 (k ^ 4 + 1) ≤ o153732 (w ^ 27)) :
    ∃ z, w915899 z ∧ z ^ 8 = -1 ∧ o153732 (k ^ 2 - z ^ 4) ≤ o153732 (w ^ 19) ∧ o153732 (k - z ^ 2) ≤ o153732 (w ^ 11) := by
  obtain ⟨i, ci, hi⟩ := (w915899.v122109.v480196 : w915899 (-1 : w321541 K t)).v485831 two_pos
  obtain ⟨i', ci', e1, w747348⟩ := C.w164789 (r := w ^ 19) (w292559.pow 2) ci (w841412 four_ne_zero (by linear_combination (i ^ 2 - 1) * hi))
    (((congrArg o153732 (by linear_combination -hi)).trans_le h).trans_eq (congrArg o153732 (by linear_combination w ^ 19 * h2)))
  obtain ⟨j, w391106, rfl⟩ := ci'.v485831 two_pos
  rw [hi] at e1
  obtain ⟨j', w012244, e2, w583709⟩ := C.w164789 (r := w ^ 11) w292559 w391106
    (w841412 (n := 8) (by norm_num) (by linear_combination (j ^ 4 - 1) * e1))
    (w747348.trans_eq (congrArg o153732 (by linear_combination w ^ 11 * h2)))
  obtain ⟨z, w684624, rfl⟩ := w012244.v485831 two_pos
  exact ⟨z, w684624, by linear_combination e1 + (z ^ 4 + j ^ 2) * e2,
    (congrArg o153732 (by linear_combination -e2)).trans_le w747348, w583709⟩
theorem v479324.w524655 (C : v479324 K t) {μ a b w p q k l r s : w321541 K t} (w125023 : w915899 μ) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * b)
    (ha : o153732 (a - (1 + T)) < 1) (hb : o153732 (b - (1 + T)) < 1) (w364621 : w915899 w) (h2 : w ^ 8 = 2) (w955580 : o153732 μ = o153732 w) (cp : w915899 p)
    (w729349 : w915899 q) (w292559 : w915899 k) (cl : w915899 l) (w951349 : o153732 p = 1) (w770535 : o153732 q = 1)
    (h1 : C.x ^ 2 + k * T ^ 2 - w ^ 2 * p * C.z = w ^ 14 * r) (h3 : C.z ^ 2 + l - w ^ 2 * q * (C.x * T) = w ^ 14 * s) :
    ∃ w617143 w020316 al e1 e2, w915899 w617143 ∧ w915899 w020316 ∧ w915899 al ∧ w915899 e1 ∧ w915899 e2 ∧ w617143 ^ 8 = -1 ∧ w020316 ^ 8 = -1 ∧ al ^ 4 = 2 ∧
      o153732 (al * e1) < o153732 (2 : w321541 K t) ∧ o153732 (al * e2) < o153732 (2 : w321541 K t) ∧
      o153732 (C.x ^ 2 + (w617143 * T) ^ 2 - al * (C.z * w020316) - e1 * (C.z * w020316)) < o153732 (2 * al) ∧
      o153732 (C.z ^ 2 + w020316 ^ 2 - al * (C.x * (w617143 * T)) - e2 * (C.x * (w617143 * T))) < o153732 (2 * al) := by
  have w579066 : w ≠ 0 := by rintro rfl; exact C.w185156 (by simpa using h2.symm)
  have hw : o153732 w < 1 := lt_of_pow_lt_pow_left₀ 8 zero_le_one (by rw [← w627039, h2, C.w570428]; norm_num)
  obtain ⟨X, hX⟩ : ∃ X, X = p ^ 4 - l ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = q ^ 4 - k ^ 2 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = k * p ^ 2 - l * q ^ 2 := ⟨_, rfl⟩
  have w766565 : w915899 X := by rw [hX]; cn
  have w234395 : w915899 Y := by rw [hY]; cn
  have w930378 : w915899 D := by rw [hD]; cn
  obtain ⟨W₁, W₂, W₃, w921259, e⟩ := w865425 h2 h1 h3 C.eq hX hY hD
  have mono : ∀ {x : w321541 K t} (i j n : ℕ) (y : w321541 K t), o153732 x ≤ o153732 (w ^ i) → n ≤ j + i → o153732 (w ^ j * x * y) ≤ o153732 (w ^ n) :=
    fun i j n y h hn => ((w597236 _ _).trans ((w364621.pow j).w968797 h)).trans (by
      rw [← pow_add, w627039, w627039]; exact pow_le_pow_of_le_one (w267802 _) hw.le hn)
  have z0 : ∀ x : w321541 K t, o153732 x ≤ o153732 (w ^ 0) := fun x => by rw [pow_zero, w276962]; exact w240676 x
  have step : ∀ i j n, n + 25 ≤ 26 + i → n + 25 ≤ 34 + j → n + 25 ≤ 36 + 0 → o153732 X ≤ o153732 (w ^ i) → o153732 Y ≤ o153732 (w ^ i) →
      o153732 D ≤ o153732 (w ^ j) → o153732 X ≤ o153732 (w ^ (n + 8)) ∧ o153732 Y ≤ o153732 (w ^ (n + 8)) ∧ o153732 D ≤ o153732 (w ^ n) ∧
        o153732 (k ^ 4 + 1) ≤ o153732 (w ^ (n + 16)) ∧ o153732 (l ^ 4 + 1) ≤ o153732 (w ^ (n + 16)) := fun i j n a1 a2 a3 w034423 w397505 w044916 => by
    obtain ⟨w709898, w277002, w623347, w583709, w462446⟩ := C.w222408 (ρ := w ^ (n + 24)) w125023 (w731569 ((w949011 w579066).trans_eq w955580.symm)) (w955580.trans_lt hw)
      hz hx ha hb (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) (by cn) ((congrArg o153732 e).trans_le (by
        rw [w534527, w125023.w922447, w955580, ← w364621.w922447, ← pow_succ']
        exact (congrArg o153732 (by ring)).trans_le (w317951 (w317951 (w317951 (mono i 26 _ W₁ w397505 a1) (mono i 26 _ W₂ w034423 a1))
          (mono j 34 _ W₃ w044916 a2)) (mono 0 36 _ 1 (z0 w921259) a3))))
    rw [w534527, mul_assoc, cp.v482476 w951349, w729349.v482476 w770535, add_comm n, pow_add] at w462446
    replace w462446 := (w364621.pow 24).w741303 (pow_ne_zero _ w579066) w462446
    rw [w534527, w729349.v482476 w770535, show n + 24 = 14 + (n + 10) by ring, pow_add] at w623347
    rw [cp.v482476 w951349, show n + 24 = 14 + (n + 10) by ring, pow_add] at w583709
    have c1 : o153732 Y ≤ o153732 (w ^ (n + 8)) := (((cp.pow 2).v482476 (by rw [w627039, w951349, one_pow]) Y).symm.trans
      (congrArg o153732 (by ring))).trans_le (w317951 (mono _ 0 _ 1 ((w364621.pow 14).w741303 (pow_ne_zero _ w579066) w623347) (by omega))
        (mono n 8 _ k w462446 (by omega)))
    have w915672 : o153732 X ≤ o153732 (w ^ (n + 8)) := (((w729349.pow 2).v482476 (by rw [w627039, w770535, one_pow]) X).symm.trans
      (congrArg o153732 (by ring))).trans_le (w761099 (mono _ 0 _ 1 ((w364621.pow 14).w741303 (pow_ne_zero _ w579066) w583709) (by omega))
        (mono n 8 _ l w462446 (by omega)))
    rw [w534527] at w709898
    exact ⟨w915672, c1, w462446,
      (congrArg o153732 (by ring)).trans_le (w761099 (mono _ 0 _ 1 w709898 (by omega)) (mono _ 8 _ (k ^ 2) c1 (by omega))),
      (congrArg o153732 (by ring)).trans_le (w761099 (mono _ 0 _ 1 w277002 (by omega)) (mono _ 8 _ (l ^ 2) w915672 (by omega)))⟩
  obtain ⟨a1, a2, a3, -⟩ := step 0 0 1 (by omega) (by omega) (by omega) (z0 _) (z0 _) (z0 _)
  obtain ⟨a1, a2, a3, -⟩ := step _ _ 10 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨a1, -, a3, w560602, w531508⟩ := step _ _ 11 (by omega) (by omega) (by omega) a1 a2 a3
  obtain ⟨w617143, c1, e1, -, w747348⟩ := C.zeta h2 w292559 w560602
  obtain ⟨w020316, w915672, e2, w583709, w462446⟩ := C.zeta h2 cl w531508
  obtain ⟨ε, w942649, w694113, w810668⟩ := C.w164789 (u := (p * w020316 ^ 7) ^ 2) (r := w ^ 11) (by cn) w915899.v122109 w276962
    (((congrArg o153732 (by linear_combination (w020316 ^ 8 - 1) * (w020316 ^ 16 + 1) * e2 - w020316 ^ 28 * hX)).trans_le
      ((w553154 (w020316 ^ 28) _).trans (w317951 a1 w583709))).trans_eq (congrArg o153732 (by linear_combination w ^ 11 * h2)))
  have w623347 : o153732 ((q * w617143 ^ 7) ^ 2 - ε) ≤ o153732 (w ^ 11) := (congrArg o153732 (by
      linear_combination p ^ 2 * w020316 ^ 14 * (w617143 ^ 8 - 1) * e1 - q ^ 2 * w617143 ^ 14 * (w020316 ^ 8 - 1) * e2 +
        (w617143 * w020316) ^ 14 * hD)).trans_le (w761099 w810668 ((w553154 ((w617143 * w020316) ^ 14) _).trans
      (w317951 (w761099 a3 ((w597236 _ (p ^ 2)).trans w747348)) ((w597236 _ (q ^ 2)).trans w462446))))
  obtain ⟨η, w855561, rfl⟩ := w942649.v485831 two_pos
  have w987726 : o153732 η = 1 := w841412 four_ne_zero (by linear_combination w694113)
  have lt : ∀ i j, i < j → o153732 (w ^ j) < o153732 (w ^ i) := fun i j h => by
    rw [w627039, w627039]; exact pow_lt_pow_right_of_lt_one₀ (w949011 w579066) hw h
  have fin : ∀ {P : w321541 K t}, o153732 (P ^ 2 - η ^ 2) ≤ o153732 (w ^ 11) → o153732 (w ^ 2 * η * (w ^ 2 * (-P - η))) < o153732 (2 : w321541 K t) := by
    intro P h
    have e : (-P - η) ^ 2 = P ^ 2 - η ^ 2 - w ^ 8 * (η * (-P - η)) := by linear_combination η * (-P - η) * h2
    have f1 : o153732 (-P - η) < 1 := (w003788 (g := w ^ 0) ((congrArg o153732 e).trans_lt ((w376164 (h.trans_lt (lt 0 11 (by omega)))
      ((w597236 _ _).trans_lt (lt 0 8 (by omega)))).trans_eq (congrArg o153732 (by ring))))).trans_le (w240676 _)
    have f2 : o153732 (-P - η) < o153732 (w ^ 4) := w003788 ((congrArg o153732 e).trans_lt ((w376164 (h.trans_lt (lt 8 11 (by omega)))
      ((w364621.pow 8).v269580 (pow_ne_zero _ w579066) ((w553154 _ _).trans_lt f1))).trans_eq (congrArg o153732 (by ring))))
    exact ((congrArg o153732 (by ring)).trans_le (w553154 η _)).trans_lt (((w364621.pow 4).up (pow_ne_zero _ w579066) f2).trans_eq
      (congrArg o153732 (by linear_combination h2)))
  have w002111 : o153732 (w ^ 10) = o153732 (2 * (w ^ 2 * η)) := (w855561.v482476 w987726 _).symm.trans
    (congrArg o153732 (by linear_combination w ^ 2 * η * h2))
  refine ⟨w617143, w020316, w ^ 2 * η, w ^ 2 * (-(p * w020316 ^ 7) - η), w ^ 2 * (-(q * w617143 ^ 7) - η), c1, w915672,
    by cn, by cn, by cn, e1, e2, by linear_combination w ^ 8 * w694113 + h2,
    fin w810668, fin w623347, ?_, ?_⟩
  · exact ((congrArg o153732 (by linear_combination h1 + w ^ 2 * p * C.z * e2)).trans_lt (w376164
      ((w597236 _ r).trans_lt (lt 10 14 (by omega))) (((w597236 _ (T ^ 2)).trans w747348).trans_lt (lt 10 11 (by omega))))).trans_eq w002111
  · exact ((congrArg o153732 (by linear_combination h3 + w ^ 2 * q * C.x * T * e1)).trans_lt (w376164
      ((w597236 _ s).trans_lt (lt 10 14 (by omega))) (w462446.trans_lt (lt 10 11 (by omega))))).trans_eq w002111

end w439130.w208215
