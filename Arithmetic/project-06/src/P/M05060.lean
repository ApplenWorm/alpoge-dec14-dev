import P.M80970
import P.M81492

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959
open w357961.w560388 (sig)
open w357961.w560388.w574028 (ex w179394)

namespace w696014

theorem w124476 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A) (f : MvPolynomial ι ℤ) :
    φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w866424 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : w300491 p ι S) (f : κ → MvPolynomial ι ℤ)
    (Q : v129527 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z (ev K (fun _ : κ => n) (fun k => aeval (w317477 p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun k => ?_) Q
  rw [w300491.map, w124476, w124476, w124476]
  congr 2
  funext i
  exact w920867 (K := K) (dep := fun _ : ι => n) z i

theorem v679772 {ι : Type} {dep : ι → ℕ} {A : v129527 K dep} {v : v973332 dep} {M : ℕ} (h : X v ^ M ∣ A) {a : v174850 dep}
    (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := w367133 ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

theorem w374768 {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep} (v : v973332 dep) (k : ℕ) {a : v174850 dep}
    (ha : a ∈ Q.support) : Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

theorem w969414 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3} {g : ℝ} (z : w300491 p (Fin 3) S)
    {Q : v129527 K (w158898 2 (m + 1))} (hQ : ev K _ (w296434 p K m v e) Q ∈ w755000 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (w158898 2 (m + 1)) (fun k => sig v e z (w270500.w085426 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (v514491 m) ^ M ∣ ev K _ (w296434 p K m v e) Q := w270500.w524617 fun a ha => by
    have h2 : g ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (w158898 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (w270500.w085426 k)) = sig v e y (w270500.w085426 k) := by
    intro A _ y k
    have := w270500.w038745 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
    simpa using this
  have h3 : w296434 p K m v e = fun k => aeval (w317477 p (w158898 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (w270500.w085426 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, w695311, h3, w866424] at h2
  simp only [key] at h2
  exact h2

variable {r m : ℕ}

theorem w445827 (y : v574918 r) : (w317477 p (w049505 r m) K y).coeff 0 = X (w602648 y) := by
  simp [w317477, WittVector.coeff_mk, w602648]

theorem w780892 (y : v574918 r) : w569591 p K r m y = X (w602648 y) ^ p ^ m := by
  rw [w569591, w199037, aeval_X, w445827]
  rfl

theorem w706964 {y : v574918 r} (h0 : y ≠ v574918.v604374) (h1 : y ≠ v574918.w277002) : w307392 p K r m (X (w602648 y)) = X (w602648 y) := by
  rw [w307392, w695311]
  show (if y = v574918.v604374 then _ else if y = v574918.w277002 then _ else w317477 p (w049505 r m) K y).coeff 0 = _
  rw [if_neg h0, if_neg h1, w445827]

variable (p K r m) in
def v929462 : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
  ![w317477 p (w049505 r m) K v574918.v599770 ^ r * aeval (w317477 p (w049505 r m) K) (w461374 r),
    w317477 p (w049505 r m) K v574918.v641011 ^ r * aeval (w317477 p (w049505 r m) K) (w109442 r)]

theorem w975290 (P : v129527 K (w158898 2 (m + 1))) :
    w307392 p K r m (ev K (w158898 2 (m + 1)) (w472556 p K r m) P) = ev K (w158898 2 (m + 1)) (v929462 p K r m + w472556 p K r m) P := by
  have h1 : w472556 p K r m = fun k => aeval (w317477 p (w049505 r m) K)
      ((![X v574918.v599770 ^ r * X v574918.v604374, X v574918.v641011 ^ r * X v574918.w277002] : Fin 2 → MvPolynomial (v574918 r) ℤ) k) := by
    funext k
    fin_cases k <;> simp [w472556]
  conv_lhs => rw [h1, w307392, w866424]
  congr 2
  funext k
  fin_cases k
  · simp [v929462, w472556]
    ring
  · simp [v929462, w472556]
    ring

theorem w958935 (k : Fin 2) :
    w548559.w265716 (w039200 (w049505 r m) K (m + 1) {v574918.v604374, v574918.w277002} (0 : w300491 p (v574918 r) K)) (-1) m (w472556 p K r m k) := by
  have h : ∀ y : v574918 r, w548559.w265716 (w039200 (w049505 r m) K (m + 1) {v574918.v604374, v574918.w277002} (0 : w300491 p (v574918 r) K))
      (if y ∈ ({v574918.v604374, v574918.w277002} : Finset (v574918 r)) then -1 else 0) m (w317477 p (w049505 r m) K y) := fun y => by
    have := w651624 (dep := w049505 r m) (K := K) (n := m + 1) {v574918.v604374, v574918.w277002} (0 : w300491 p (v574918 r) K) y
      (Nat.lt_succ_self m)
    simpa [w300491.map] using this
  fin_cases k
  · exact (((h v574918.v599770).pow r).mul (h v574918.v604374)).v712382 (by simp)
  · exact (((h v574918.v641011).pow r).mul (h v574918.w277002)).v712382 (by simp)

theorem w534719 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (w270500.w085426 k)) = ![y ^ e * z, x] ∧
    (fun k => sig 1 e ![x, y, z] (w270500.w085426 k)) = ![x, y ^ e * z] ∧
    (fun k => sig 2 e ![x, y, z] (w270500.w085426 k)) = ![y ^ e * z - x, x] := by
  refine ⟨?_, ?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

theorem w869439 {A : Type} [CommRing A] (w : v574918 r → A) (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : Fin 3 → A,
    z 1 = w (v574918.u v j) ∧ ![w v574918.v599770 ^ r * aeval w (w461374 r), w v574918.v641011 ^ r * aeval w (w109442 r)] =
      fun k => sig v (ex r j) z (w270500.w085426 k) := by
  have h3 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, aeval w (w857491 r v) = w (v574918.u v j) ^ ex r j * c := by
    rw [w857491, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_pow, aeval_X]
    exact ⟨_, rfl⟩
  have w986238 : aeval w (w461374 r) = aeval w (w857491 r 0) *
      (aeval w (w857491 r 2) * w (v574918.q 1) + w v574918.v641011 ^ r * aeval w (w857491 r 1) * w (v574918.q 2)) := by
    simp only [w461374, map_mul, map_add, map_pow, aeval_X]
  have w779527 : aeval w (w109442 r) = aeval w (w857491 r 1) *
      (aeval w (w857491 r 2) * w (v574918.q 0) - w v574918.v599770 ^ r * aeval w (w857491 r 0) * w (v574918.q 2)) := by
    simp only [w109442, map_mul, map_sub, map_pow, aeval_X]
  rcases h3 with rfl | rfl | rfl
  · refine ⟨![w v574918.v641011 ^ r * aeval w (w109442 r), w (v574918.u 0 j), c * w v574918.v599770 ^ r *
      (aeval w (w857491 r 2) * w (v574918.q 1) + w v574918.v641011 ^ r * aeval w (w857491 r 1) * w (v574918.q 2))], rfl, ?_⟩
    rw [(w534719 _ _ _ _).1]
    congr 1
    rw [w986238, hc]
    ring
  · refine ⟨![w v574918.v599770 ^ r * aeval w (w461374 r), w (v574918.u 1 j), c * w v574918.v641011 ^ r *
      (aeval w (w857491 r 2) * w (v574918.q 0) - w v574918.v599770 ^ r * aeval w (w857491 r 0) * w (v574918.q 2))], rfl, ?_⟩
    rw [(w534719 _ _ _ _).2.1]
    congr 2
    rw [w779527, hc]
    ring
  · refine ⟨![w v574918.v641011 ^ r * aeval w (w109442 r), w (v574918.u 2 j), c *
      (w v574918.v599770 ^ r * aeval w (w857491 r 0) * w (v574918.q 1) + w v574918.v641011 ^ r * aeval w (w857491 r 1) * w (v574918.q 0))], rfl, ?_⟩
    rw [(w534719 _ _ _ _).2.2]
    congr 1
    rw [w986238, w779527, hc]
    ring

theorem w940095 (v : Fin 3) (j : Fin (r ^ 2 + 1)) : ∃ z : w300491 p (Fin 3) (v129527 K (w049505 r m)),
    z 1 = w317477 p (w049505 r m) K (v574918.u v j) ∧ v929462 p K r m = fun k => sig v (ex r j) z (w270500.w085426 k) :=
  w869439 (w317477 p (w049505 r m) K) v j

theorem w078458 {T e l s m x : ℝ} (hT : T = 8 * (m + 1) ^ 2) (he : 2 ≤ e) (hs : 0 ≤ s) (hm : 0 ≤ m) (hx : x ≤ 1) :
    (e - 1) * (T * (l - (2 * s + 1))) ≤ T * ((e - 1) * l - s * e) - (e + m + 1) * x := by
  have h1 : (e + m + 1) * x ≤ e + m + 1 := mul_le_of_le_one_right (by linarith) hx
  have h2 : 8 * m + 8 ≤ T := by nlinarith
  have h3 : (8 * m + 8) * (e - 1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  have h4 : 0 ≤ T * (s * (e - 2)) := mul_nonneg (by linarith) (mul_nonneg hs (by linarith))
  have h5 : 0 ≤ m * (e - 2) := mul_nonneg hm (by linarith)
  nlinarith

theorem w314640.v193183 {s l : ℕ} {y : v574918 r} (h0 : y ∉ ({v574918.v604374, v574918.w277002} : Finset (v574918 r))) (h1 : ∀ v j, y ≠ v574918.u v j)
    {N : ℕ} {a : v174850 (w049505 r m)} (h : w314640 p r s l m (Finsupp.single (w602648 y) N + a)) : w314640 p r s l m a := by
  rcases h with h | h
  · left
    have e : v957260 p (w502878 ({v574918.v604374, v574918.w277002} : Finset (v574918 r))) (Finsupp.single (w602648 (m := m) y) N) = 0 := by
      rw [v957260, Finsupp.weight_single]
      show N • (w502878 _ y * _) = 0
      rw [w502878, if_neg h0, zero_mul, smul_zero]
    rwa [w763942, e, zero_add] at h
  · right
    intro v j hj
    have ne : w602648 (m := m) (v574918.u v j) ≠ w602648 y := fun e => h1 v j (congrArg (fun x => x.1.1) e).symm
    have := h v j hj
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne ne, zero_add] at this

end w696014
open w696014

theorem w171056 : w422748 := by
  classical
  intro p _ r s l m P w300491 hr hl _ hP hE a ha
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 := congrArg (w307392 p (w357961.w080701.w702044 p) r m) hE
  rw [w975290, v393700 _ _ P subset_rfl, w780892, w780892, map_mul, map_pow, map_mul, map_pow, map_pow,
    w706964 (by simp) (by simp), w706964 (by simp) (by simp), mul_pow, ← pow_mul, ← pow_mul, mul_assoc] at h1
  have h2 := w374768 (w602648 v574918.v599770) (p ^ m * w191955 r s l m)
    (w374768 (w602648 v574918.v641011) (p ^ m * w191955 r s l m) ha)
  rw [← h1] at h2
  refine w314640.v193183 (y := v574918.v641011) (N := p ^ m * w191955 r s l m) (by simp) (by simp)
    (w314640.v193183 (y := v574918.v599770) (N := p ^ m * w191955 r s l m) (by simp) (by simp) ?_)
  generalize Finsupp.single (w602648 v574918.v599770) (p ^ m * w191955 r s l m) + (Finsupp.single (w602648 v574918.v641011) (p ^ m * w191955 r s l m) + a) = a'
    at h2 ⊢
  obtain ⟨I, -, hI⟩ := Finset.mem_biUnion.1 (support_sum h2)
  by_cases hd : 1 ≤ v957260 p 1 I
  · left
    obtain ⟨b, -, c, hc, rfl⟩ := w367133 hI
    have h3 := w270500.w368468 (dep := w049505 r m) (fun _ => le_rfl) (w958935 (p := p)
      (K := w357961.w080701.w702044 p) (r := r) (m := m)) I
    rw [w540329, AlgHom.id_apply] at h3
    have h4 := w910113.1 h3 c hc
    have h5 := w073840 (p := p) (w270500.w014659 ({v574918.v604374, v574918.w277002} : Finset (v574918 r))) b
    rw [w763942]
    linarith
  · right
    intro v j hj
    obtain ⟨z, hz, hb⟩ := w940095 (p := p) (K := w357961.w080701.w702044 p) (m := m) v j
    have h3 := w201001.1 ((w299747.1 hP).2 v (ex r j) (by omega) (w179394 (by omega) j).2) I
    have h4 := w969414 (M := (ex r j - 1) * (w355979 m * (l - (2 * s + 1))) * p ^ m) z h3 (by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub hl]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have := w078458 (T := w355979 m) (e := ex r j) (l := l) (s := s) (m := m) (x := v957260 p 1 I)
        (by rw [w355979]; push_cast; ring) (by exact_mod_cast hj) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (not_le.1 hd).le
      rw [w355979] at this ⊢
      push_cast at this ⊢
      linarith)
    rw [hz, w445827, ← hb] at h4
    exact v679772 (h4.mul_right _) hI

end w439130.A
