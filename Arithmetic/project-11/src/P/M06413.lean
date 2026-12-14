import P.M80614
import P.M50092
import P.M81492
import P.M01690

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)
open w357961.w560388 (sig)
open w357961.w560388.w574028 (ex w179394)

private theorem w306758 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f :=
  comp_aeval_apply u φ.toIntAlgHom f

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w821194 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ}
    (z : w300491 p ι S) (f : κ → MvPolynomial ι ℤ) (Q : v129527 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (w317477 p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun k => ?_) Q
  rw [w300491.map, w306758, w306758, w306758]
  congr 2
  funext i
  exact w920867 (K := K) (dep := fun _ : ι => n) z i

private theorem w329716 {ι : Type} {dep : ι → ℕ} {A : v129527 K dep} {v : v973332 dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : v174850 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := w367133 ha
  rw [X_pow_eq_monomial] at hb
  simp [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem w850060 {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep}
    (v : v973332 dep) (k : ℕ) {a : v174850 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rwa [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul, ← mem_support_iff]

private theorem w966866 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : w300491 p (Fin 3) S) {Q : v129527 K (w158898 2 (m + 1))}
    (hQ : ev K _ (w296434 p K m v e) Q ∈ w755000 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (w158898 2 (m + 1)) (fun k => sig v e z (w270500.w085426 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (v514491 m) ^ M ∣ ev K _ (w296434 p K m v e) Q := w270500.w524617 fun a ha => by
    have h2 : g ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (w270500.w085426 k)) =
        sig v e y (w270500.w085426 k) := fun y k => by
    simpa using w270500.w038745 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] _).toRingHom X k
  have h3 : w296434 p K m v e = fun k => aeval (w317477 p (w158898 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (w270500.w085426 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  have h2 := map_dvd (ev K (w158898 3 (m + 1)) z) h1
  rw [map_pow, w695311, h3, w821194] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

omit [Fact p.Prime] in
private theorem w390454 (y : w439130.v896959.v574918 r) :
    (w317477 p (w732678 r m) K y).coeff 0 = X (w680416 y) := by
  simp [w317477, WittVector.coeff_mk, w680416]

omit [Fact p.Prime] in
private theorem w125770 (y : w439130.v896959.v574918 r) :
    w426601 p K r m y = X (w680416 y) ^ p ^ m := by
  rw [w426601, w199037, aeval_X, w390454]
  rfl

private theorem w664072 {y : w439130.v896959.v574918 r} (h0 : y ≠ w439130.v896959.v574918.v604374) (h1
    : y ≠ w439130.v896959.v574918.w277002) :
    w307392 p K r m (X (w680416 y)) = X (w680416 y) := by
  rw [w307392, w695311]
  change (if y = w439130.v896959.v574918.v604374 then _ else if y = w439130.v896959.v574918.w277002 then _ else w317477 p
      (w732678 r m) K y).coeff 0 =
    _
  simp only [h0, h1, ↓reduceIte, w390454]

variable (p K r m) in
private def w986991 : w300491 p (Fin 2) (v129527 K (w732678 r m)) :=
  ![w317477 p (w732678 r m) K w439130.v896959.v574918.v599770 ^ r * aeval (w317477 p (w732678 r m) K)
      (w200152 r),
    w317477 p (w732678 r m) K w439130.v896959.v574918.v641011 ^ r * aeval (w317477 p (w732678 r m) K) (w825678
            r)]

private theorem w829502 (P : v129527 K (w158898 2 (m + 1))) :
    w307392 p K r m (ev K (w158898 2 (m + 1)) (w921325 p K r m) P) =
      ev K (w158898 2 (m + 1)) (w986991 p K r m + w921325 p K r m) P := by
  have h1 : w921325 p K r m = fun k => aeval (w317477 p (w732678 r m) K)
      ((![X w439130.v896959.v574918.v599770 ^ r * X w439130.v896959.v574918.v604374, X w439130.v896959.v574918.v641011 ^ r * X
          w439130.v896959.v574918.w277002] : Fin 2 → MvPolynomial (w439130.v896959.v574918 r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [w921325]
  conv_lhs => rw [h1, w307392, w821194]
  congr 2
  funext k
  fin_cases k <;> simp [w986991, w921325] <;> ring

private theorem w615156 (k : Fin 2) :
    w548559.w265716 (w039200 (w732678 r m) K (m + 1) {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} (0 :
        w300491 p (w439130.v896959.v574918 r) K)) (-1) m
      (w921325 p K r m k) := by
  have h : ∀ y : w439130.v896959.v574918 r, w548559.w265716 (w039200 (w732678 r m) K (m + 1) {w439130.v896959.v574918.v604374,
      w439130.v896959.v574918.w277002}
      (0 : w300491 p (w439130.v896959.v574918 r) K)) (if y ∈ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset
          (w439130.v896959.v574918 r)) then -1 else 0) m
      (w317477 p (w732678 r m) K y) := fun y => by
    simpa [w300491.map] using w651624 (dep := w732678 r m) (K := K) (n := m + 1)
      {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} (0 : w300491 p (w439130.v896959.v574918 r) K) y (Nat.lt_succ_self
          m)
  fin_cases k
  · exact (((h w439130.v896959.v574918.v599770).pow r).mul (h w439130.v896959.v574918.v604374)).v712382 (by simp)
  · exact (((h w439130.v896959.v574918.v641011).pow r).mul (h w439130.v896959.v574918.w277002)).v712382 (by simp)

private theorem w581867 (v : Fin 3) (j : Fin (r ^ 2 + 1)) :
    ∃ z : w300491 p (Fin 3) (v129527 K (w732678 r m)), z 1 = w317477 p (w732678 r m) K
        (w439130.v896959.v574918.u v j) ∧
      w986991 p K r m = fun k => sig v (ex r j) z (w270500.w085426 k) := by
  set w := w317477 p (w732678 r m) K
  obtain ⟨c, hc⟩ : ∃ c, aeval w (w439130.v896959.w857491 r v) = w (w439130.v896959.v574918.u v j) ^ ex r j * c := by
    rw [w439130.v896959.w857491, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have w986238 : aeval w (w200152 r) = aeval w (w439130.v896959.w857491 r 0) *
      (aeval w (w439130.v896959.w857491 r 2) * w (w439130.v896959.v574918.q 1) + w w439130.v896959.v574918.v641011 ^ r * aeval w
          (w439130.v896959.w857491 r 1) * w (w439130.v896959.v574918.q 2)) := by
    simp [w200152]
  have w779527 : aeval w (w825678 r) = aeval w (w439130.v896959.w857491 r 1) *
      (aeval w (w439130.v896959.w857491 r 2) * w (w439130.v896959.v574918.q 0) - w w439130.v896959.v574918.v599770 ^ r * aeval w
          (w439130.v896959.w857491 r 0) * w (w439130.v896959.v574918.q 2)) := by
    simp [w825678]
  have sig_eq : ∀ (e : ℕ) (x y z : WittVector p (v129527 K (w732678 r m))),
      (fun k => sig 0 e ![x, y, z] (w270500.w085426 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (w270500.w085426 k)) = ![x, y ^ e * z] ∧
      (fun k => sig 2 e ![x, y, z] (w270500.w085426 k)) = ![y ^ e * z - x, x] := fun _ _ _ _ =>
    ⟨by funext k; fin_cases k <;> rfl, by funext k; fin_cases k <;> rfl,
      by funext k; fin_cases k <;> rfl⟩
  obtain rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  · refine ⟨![w w439130.v896959.v574918.v641011 ^ r * aeval w (w825678 r), w (w439130.v896959.v574918.u 0 j), c * w
      w439130.v896959.v574918.v599770 ^ r *
      (aeval w (w439130.v896959.w857491 r 2) * w (w439130.v896959.v574918.q 1) + w w439130.v896959.v574918.v641011 ^ r * aeval w
          (w439130.v896959.w857491 r 1) * w (w439130.v896959.v574918.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).1, w986991, w986238, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring
  · refine ⟨![w w439130.v896959.v574918.v599770 ^ r * aeval w (w200152 r), w (w439130.v896959.v574918.u 1 j), c *
      w w439130.v896959.v574918.v641011 ^ r *
      (aeval w (w439130.v896959.w857491 r 2) * w (w439130.v896959.v574918.q 0) - w w439130.v896959.v574918.v599770 ^ r * aeval w
          (w439130.v896959.w857491 r 0) * w (w439130.v896959.v574918.q 2))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.1, w986991, w779527, hc]
    refine congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons ?_ rfl)
    ring
  · refine ⟨![w w439130.v896959.v574918.v641011 ^ r * aeval w (w825678 r), w (w439130.v896959.v574918.u 2 j), c *
      (w w439130.v896959.v574918.v599770 ^ r * aeval w (w439130.v896959.w857491 r 0) * w (w439130.v896959.v574918.q 1) + w
          w439130.v896959.v574918.v641011 ^ r * aeval w (w439130.v896959.w857491 r 1) *
        w (w439130.v896959.v574918.q 0))], rfl, ?_⟩
    rw [(sig_eq _ _ _ _).2.2, w986991, w986238, w779527, hc]
    refine congrArg₂ Matrix.vecCons ?_ rfl
    ring

private theorem w810395 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s)
    (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

private theorem w227173.w586837 {s l : ℕ} {y : w439130.v896959.v574918 r}
    (h0 : y ∉ ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r))) (h1 : ∀ v j,
        y ≠ w439130.v896959.v574918.u v j) {N : ℕ}
    {a : v174850 (w732678 r m)}
    (h : w227173 p r s l m (Finsupp.single (w680416 y) N + a)) :
    w227173 p r s l m a := by
  refine h.imp (fun h => ?_) fun h v j hj => ?_
  · have e : v957260 p (w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r)))
        (Finsupp.single (w680416 (m := m) y) N) = 0 := by
      rw [v957260, Finsupp.weight_single]
      change N • (w502878 _ y * _) = 0
      simp [w502878, h0]
    rwa [w763942, e, zero_add] at h
  · have ne : w680416 (m := m) (w439130.v896959.v574918.u v j) ≠ w680416 y :=
      fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    simpa [Finsupp.single_eq_of_ne ne] using h v j hj

theorem w029775 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : v129527 (w702044 p) (w158898 2 (m + 1))) (w300491 : v129527 (w702044 p) (w732678 r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hP : P ∈ w516496 p (w702044 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ)
        : ℝ) s)
    (hE : ev (p := p) (w702044 p) (w158898 2 (m + 1)) (w921325 p (w702044 p) r m) P =
      (w426601 p _ r m w439130.v896959.v574918.v599770 * w426601 p _ r m w439130.v896959.v574918.v641011) ^ w685544
          r s l m * w300491) :
    ∀ a ∈ (w307392 p (w702044 p) r m w300491).support, w227173 p r s l m a := by
  classical
  intro a ha
  have h1 := congrArg (w307392 p (w702044 p) r m) hE
  rw [w829502, v393700 _ _ P subset_rfl, w125770, w125770, map_mul,
    map_pow, map_mul, map_pow, map_pow, w664072 (by simp) (by simp),
    w664072 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul,
    mul_assoc] at h1
  have h2 := w850060 (w680416 w439130.v896959.v574918.v599770)
    (p ^ m * w685544 r s l m)
    (w850060 (w680416 w439130.v896959.v574918.v641011) (p ^ m * w685544 r s
        l m) ha)
  rw [← h1] at h2
  refine .w586837 (y := w439130.v896959.v574918.v641011) (N := p ^ m * w685544 r s l m)
      (by simp) (by simp)
    (.w586837 (y := w439130.v896959.v574918.v599770) (N := p ^ m * w685544 r s l m)
        (by simp) (by simp) ?_)
  generalize Finsupp.single _ _ + (Finsupp.single _ _ + a) = a' at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ v957260 p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := w367133 hI
    have h3 := w270500.w368468 (dep := w732678 r m) (fun _ => le_rfl)
      (w615156 (p := p) (K := w702044 p) (r := r) (m := m)) I
    rw [w540329, AlgHom.id_apply] at h3
    have h4 := w910113.1 h3 c hc
    have h5 := w073840 (p := p) (w270500.w014659 ({w439130.v896959.v574918.v604374,
        w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r))) b
    rw [w763942]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := w581867 (p := p) (K := w702044 p) (m := m) v j
    have h3 := w201001.1 ((w299747.1 hP).2 v (ex r j) (by omega) (w179394 (by omega) j).2) I
    have h4 := w966866
      (M := (ex r j - 1) * (w439130.v896959.w355979 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
        Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := w810395 (T := w439130.v896959.w355979 m) (e := ex r j) (l := l) (s := s) (m := m) (x :=
          v957260 p 1 I)
        (by rw [w439130.v896959.w355979]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _)
        (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [w439130.v896959.w355979] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, w390454, ← hb] at h4
    exact w329716 (h4.mul_right _) hI

end w403962.w278415
