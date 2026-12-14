import P.M80614
import P.M50092
import P.M81492
import P.M14500

section

noncomputable section

namespace w403962.w278415

open w357961.w560388.w846893 MvPolynomial w403962.w846893
open w357961.w080701 (w702044)
open w357961.w560388 (sig)

section Division

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w104209 {A B ι : Type} [CommRing A] [CommRing B] (φ : A →+* B) (u : ι → A)
    (f : MvPolynomial ι ℤ) : φ (aeval u f) = aeval (fun i => φ (u i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

private theorem w976770 {ι κ S : Type} [CommRing S] [Algebra K S] {n : ℕ} (z : w300491 p ι S)
    (f : κ → MvPolynomial ι ℤ) (Q : v129527 K fun _ : κ => n) :
    ev K (fun _ : ι => n) z
        (ev K (fun _ : κ => n) (fun k => aeval (w317477 p (fun _ : ι => n) K) (f k)) Q) =
      ev K (fun _ : κ => n) (fun k => aeval z (f k)) Q := by
  rw [w968919]
  refine DFunLike.congr_fun (w480998 fun k => ?_) Q
  rw [w300491.map, w104209, w104209, w104209]
  congr 2
  funext i
  exact w920867 (K := K) (dep := fun _ : ι => n) z i

private theorem w329716 {ι : Type} {dep : ι → ℕ} {A : v129527 K dep} {v : v973332 dep} {M : ℕ}
    (h : X v ^ M ∣ A) {a : v174850 dep} (ha : a ∈ A.support) : M ≤ a v := by
  classical
  obtain ⟨B, rfl⟩ := h
  obtain ⟨b, hb, c, -, rfl⟩ := w367133 ha
  rw [X_pow_eq_monomial] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem w850060 {ι : Type} {dep : ι → ℕ} {Q : v129527 K dep}
    (v : v973332 dep) (k : ℕ) {a : v174850 dep} (ha : a ∈ Q.support) :
    Finsupp.single v k + a ∈ (X v ^ k * Q).support := by
  rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
  exact mem_support_iff.1 ha

private theorem w971113 {S : Type} [CommRing S] [Algebra K S] {m e M : ℕ} {v : Fin 3}
    {g : ℝ} (z : w300491 p (Fin 3) S) {Q : v129527 K (w158898 2 (m + 1))}
    (hQ : ev K _ (w296434 p K m v e) Q ∈ w755000 p K m g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    (z 1).coeff 0 ^ M ∣ ev K (w158898 2 (m + 1)) (fun k => sig v e z (w270500.w085426 k)) Q := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : X (v514491 m) ^ M ∣ ev K _ (w296434 p K m v e) Q := w270500.w524617 fun a ha => by
    have h2 : g ≤ (a (v514491 m) : ℝ) / (p : ℝ) ^ m := hQ ha
    rw [le_div_iff₀ (by positivity)] at h2
    exact_mod_cast hM.trans h2
  have h2 := map_dvd (ev K (w158898 3 (m + 1)) z) h1
  have key : ∀ {A : Type} [CommRing A] (y : Fin 3 → A) (k : Fin 2),
      aeval y (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (w270500.w085426 k)) =
        sig v e y (w270500.w085426 k) := by
    intro A _ y k
    simpa using w270500.w038745 v e (aeval y : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] A).toRingHom X k
  have h3 : w296434 p K m v e = fun k => aeval (w317477 p (w158898 3 (m + 1)) K)
      (sig v e (X : Fin 3 → MvPolynomial (Fin 3) ℤ) (w270500.w085426 k)) := by
    funext k
    rw [key]
    fin_cases k <;> rfl
  rw [map_pow, w695311, h3, w976770] at h2
  simp only [key] at h2
  exact h2

private theorem w905781 {A : Type} [CommRing A] (e : ℕ) (x y z : A) :
    (fun k => sig 0 e ![x, y, z] (w270500.w085426 k)) = ![y ^ e * z, x] ∧
      (fun k => sig 1 e ![x, y, z] (w270500.w085426 k)) = ![x, y ^ e * z] := by
  refine ⟨?_, ?_⟩ <;> funext k <;> fin_cases k <;> rfl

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

private theorem w421284 :
    (w680416 (m := m) (w439130.v896959.v574918.v599770 : w439130.v896959.v574918 r)) ≠ w680416
        w439130.v896959.v574918.v641011 := by
  intro h
  have := congrArg (fun v : v973332 (w732678 r m) => v.1.1) h
  simp [w680416] at this

private theorem w710613 {M : ℕ} {g : ℝ} {P : v129527 K (w158898 2 (m + 1))}
    (w573381 : P ∈ w530030 p K m 0 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (w680416 w439130.v896959.v574918.v599770) ^ M ∣ ev K (w158898 2 (m + 1)) (w921325 p K r m) P := by
  have h0 := w201001.1 w573381 0
  have hd : v957260 p (1 : Fin 2 → ℝ) (0 : v174850 (w158898 2 (m + 1))) = 0 := map_zero _
  rw [w379477, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := w971113 (![w921325 p K r m 1, w317477 p (w732678 r m) K
      w439130.v896959.v574918.v599770,
    w317477 p (w732678 r m) K w439130.v896959.v574918.v604374] : w300491 p (Fin 3) (v129527 K (w732678 r m))) h0 hM
  rw [(w905781 r _ _ _).1] at h
  rw [← w390454 (p := p) (K := K)]
  exact h

private theorem w708181 {M : ℕ} {g : ℝ} {P : v129527 K (w158898 2 (m + 1))}
    (w573381 : P ∈ w530030 p K m 1 r g) (hM : (M : ℝ) ≤ g * (p : ℝ) ^ m) :
    X (w680416 w439130.v896959.v574918.v641011) ^ M ∣ ev K (w158898 2 (m + 1)) (w921325 p K r m) P := by
  have h0 := w201001.1 w573381 0
  have hd : v957260 p (1 : Fin 2 → ℝ) (0 : v174850 (w158898 2 (m + 1))) = 0 := map_zero _
  rw [w379477, Module.End.one_apply, hd, mul_zero, sub_zero] at h0
  have h := w971113 (![w921325 p K r m 0, w317477 p (w732678 r m) K
      w439130.v896959.v574918.v641011,
    w317477 p (w732678 r m) K w439130.v896959.v574918.w277002] : w300491 p (Fin 3) (v129527 K (w732678 r m))) h0 hM
  rw [(w905781 r _ _ _).2] at h
  rw [← w390454 (p := p) (K := K)]
  exact h

private theorem w295339 (U : Finset (w439130.v896959.v574918 r)) (y : w439130.v896959.v574918 r) :
    w548559.w265716 (w100584 p (w732678 r m) K (m + 1) U) (if y ∈ U then 1 else 0) m
      (w317477 p (w732678 r m) K y) := by
  simpa [w732678] using
    w278581 (p := p) (dep := w732678 r m) (K := K) (n := m + 1) U y m

private theorem w814938 (U : Finset (w439130.v896959.v574918 r)) (y y' : w439130.v896959.v574918 r) :
    w548559.w265716 (w100584 p (w732678 r m) K (m + 1) U)
      ((r : ℤ) * (if y ∈ U then 1 else 0) + (if y' ∈ U then 1 else 0)) m
      (w317477 p (w732678 r m) K y ^ r * w317477 p (w732678 r m) K y') :=
  ((w295339 U y).pow r).mul (w295339 U y')

private theorem w864392 (U : Finset (w439130.v896959.v574918 r)) (c0 c1 : ℕ)
    (h0 : w548559.w265716 (w100584 p (w732678 r m) K (m + 1) U) (c0 : ℤ) m (w921325 p K r m 0))
    (h1 : w548559.w265716 (w100584 p (w732678 r m) K (m + 1) U) (c1 : ℤ) m (w921325 p K r m 1))
    {B : ℝ} {P : v129527 K (w158898 2 (m + 1))} (hP : ∀ i : Fin 2, P ∈ w271546 p _ K (w502878 {i}) B) :
    ev K (w158898 2 (m + 1)) (w921325 p K r m) P ∈
      w271546 p (w732678 r m) K (w502878 U) (((c0 + c1 : ℕ) : ℝ) * B) := by
  classical
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hc : ∀ i : Fin 2, w548559.w265716 (w100584 p (w732678 r m) K (m + 1) U)
      ((![(c0 : ℤ), (c1 : ℤ)] : Fin 2 → ℤ) i) m (w921325 p K r m i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have w895881 : ∀ a ∈ P.support, ∀ i : Fin 2, (w731930 p a i : ℝ) ≤ B * (p : ℝ) ^ m := by
    intro a ha i
    have h := w606670.1 (hP i) a ha
    rw [w723958, Finset.sum_eq_single i (fun b _ hb => by simp [w502878, hb]) (by simp)] at h
    simp only [w502878, Finset.mem_singleton_self, ↓reduceIte, one_mul, w158898] at h
    rw [div_le_iff₀ (pow_pos hp _), pow_succ] at h
    nlinarith
  have w107372 := w566167 (Q := P) (w100584 p (w732678 r m) K (m + 1) U)
    w270500.w994173 w270500.w475253 (z := w921325 p K r m)
    (g := ![(c0 : ℤ), (c1 : ℤ)]) (fun l j hj => hc l j (Nat.lt_succ_iff.1 hj))
    (x := ⌊((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m⌋) fun a ha => by
      rw [Int.le_floor, Fin.sum_univ_two]
      have w085608 := mul_le_mul_of_nonneg_left (w895881 a ha 0) (Nat.cast_nonneg (α := ℝ) c0)
      have f1 := mul_le_mul_of_nonneg_left (w895881 a ha 1) (Nat.cast_nonneg (α := ℝ) c1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast
      nlinarith
  have h3 := w270500.w957321 (fun _ => le_refl _) w107372
  refine w606670.2 fun a ha => (w606670.1 h3 a ha).trans ?_
  have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (((c0 + c1 : ℕ) : ℝ) * B * (p : ℝ) ^ m))
    hp.le
  rw [div_le_iff₀ (pow_pos hp _), pow_succ]
  nlinarith

private theorem w535114 (ω : w439130.v896959.v574918 r → ℝ) (y : w439130.v896959.v574918 r) (g : ℕ) :
    v957260 p ω (Finsupp.single (w680416 (m := m) y) (p ^ m * g)) = ω y * g := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [w270500.w221478, w269440]
  simp only [w680416, w732678, zero_add, pow_one]
  push_cast
  field_simp
  ring

end Division

theorem w746216 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (P : v129527 (w702044 p) (w158898 2 (m + 1))) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p)
    (hP : P ∈ w516496 p (w702044 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s) :
    ∃ w300491 : v129527 (w702044 p) (w732678 r m),
      ev (p := p) (w702044 p) (w158898 2 (m + 1)) (w921325 p (w702044 p) r m) P =
      (w426601 p _ r m w439130.v896959.v574918.v599770 * w426601 p _ r m w439130.v896959.v574918.v641011) ^ w685544
          r s l m * w300491 ∧
      w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v604374}) ((w439130.v896959.w355979 m * (l + s)
          : ℕ) : ℝ) ∧
      w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.w277002}) ((w439130.v896959.w355979 m * (l + s)
          : ℕ) : ℝ) ∧
      w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v599770}) ((w439130.v896959.w355979 m * (l + 2 * s
          * r) : ℕ) : ℝ) ∧
      w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v641011}) ((w439130.v896959.w355979 m * (l + 2 * s *
          r) : ℕ) : ℝ) ∧
      w300491 ∈ w271546 p (w732678 r m) _ (w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002,
          w439130.v896959.v574918.v599770, w439130.v896959.v574918.v641011}ᶜ)) 0 := by
  classical
  obtain ⟨hPi, w573381⟩ := w299747.1 hP
  have hr1 : 1 ≤ r := by omega
  have hle : s * r ≤ (r - 1) * l := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [show k + 2 - 1 = k + 1 by omega]
    nlinarith [Nat.mul_le_mul_left (k + 1) hl]
  set g := w685544 r s l m
  have hg : ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((r : ℝ) - 1) * (l : ℝ) - (s : ℝ) * (r : ℝ)) = g := by
    simp only [g, w685544, w439130.v896959.w355979]
    push_cast [Nat.cast_sub hle, Nat.cast_sub hr1]
    ring
  have w961853 := w573381 0 r hr1 (by nlinarith)
  have hv1 := w573381 1 r hr1 (by nlinarith)
  rw [hg] at w961853 hv1
  have hM : ((p ^ m * g : ℕ) : ℝ) ≤ (g : ℝ) * (p : ℝ) ^ m := by
    push_cast
    rw [mul_comm]
  obtain ⟨F, hF⟩ := w710613 w961853 hM
  have w768197 : ∀ b ∈ F.support, p ^ m * g ≤ b (w680416 w439130.v896959.v574918.v641011) := by
    intro b hb
    have h := w329716 (w708181 hv1 hM)
      (by rw [hF]; exact w850060 _ _ hb)
    simpa [Finsupp.single_apply, w421284] using h
  obtain ⟨w300491, w462405⟩ := w270500.w524617 w768197
  rw [w462405] at hF
  have hB : ∀ (U : Finset (w439130.v896959.v574918 r)) (c0 c1 : ℕ),
      w548559.w265716 (w100584 p (w732678 r m) (w702044 p) (m + 1) U) (c0 : ℤ) m
        (w921325 p (w702044 p) r m 0) →
      w548559.w265716 (w100584 p (w732678 r m) (w702044 p) (m + 1) U) (c1 : ℤ) m
        (w921325 p (w702044 p) r m 1) →
      ∀ b ∈ w300491.support, w502878 U w439130.v896959.v574918.v599770 * (g : ℝ) + (w502878 U w439130.v896959.v574918.v641011 * (g : ℝ) +
          v957260 p (w502878 U) b) ≤
        ((c0 + c1 : ℕ) : ℝ) * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + (s : ℝ))) := by
    intro U c0 c1 h0 h1 b hb
    have h := w606670.1 (w864392 U c0 c1 h0 h1 hPi) _ (by
      rw [hF]
      exact w850060 _ _ (w850060 _ _ hb))
    rwa [w763942, w763942, w535114, w535114] at h
  have eT : ∀ x : ℕ, ((w439130.v896959.w355979 m * x : ℕ) : ℝ) = ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (x : ℝ) :=
      by
    intro x; rw [w439130.v896959.w355979, Nat.cast_mul]
  refine ⟨w300491, by rw [hF, w125770, w125770, mul_pow, ← pow_mul, ← pow_mul, mul_assoc],
    ?_, ?_, ?_, ?_, ?_⟩
  · refine w606670.2 fun b hb => ?_
    have h := hB {w439130.v896959.v574918.v604374} 1 0 ((w814938 _ w439130.v896959.v574918.v599770
        w439130.v896959.v574918.v604374).v712382 (by simp))
      ((w814938 _ w439130.v896959.v574918.v641011 w439130.v896959.v574918.w277002).v712382 (by simp)) b hb
    have w674330 : w502878 ({w439130.v896959.v574918.v604374} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v599770 = 0 :=
        by simp [w502878]
    have w399631 : w502878 ({w439130.v896959.v574918.v604374} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v641011 = 0 :=
        by simp [w502878]
    rw [w674330, w399631] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine w606670.2 fun b hb => ?_
    have h := hB {w439130.v896959.v574918.w277002} 0 1 ((w814938 _ w439130.v896959.v574918.v599770
        w439130.v896959.v574918.v604374).v712382 (by simp))
      ((w814938 _ w439130.v896959.v574918.v641011 w439130.v896959.v574918.w277002).v712382 (by simp)) b hb
    have w674330 : w502878 ({w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v599770 = 0 :=
        by simp [w502878]
    have w399631 : w502878 ({w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v641011 = 0 :=
        by simp [w502878]
    rw [w674330, w399631] at h
    rw [eT]
    push_cast at h ⊢
    linarith
  · refine w606670.2 fun b hb => ?_
    have h := hB {w439130.v896959.v574918.v599770} r 0 ((w814938 _ w439130.v896959.v574918.v599770
        w439130.v896959.v574918.v604374).v712382 (by simp))
      ((w814938 _ w439130.v896959.v574918.v641011 w439130.v896959.v574918.w277002).v712382 (by simp)) b hb
    have w674330 : w502878 ({w439130.v896959.v574918.v599770} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v599770 = 1 :=
        by simp [w502878]
    have w399631 : w502878 ({w439130.v896959.v574918.v599770} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v641011 = 0 :=
        by simp [w502878]
    rw [w674330, w399631, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine w606670.2 fun b hb => ?_
    have h := hB {w439130.v896959.v574918.v641011} 0 r ((w814938 _ w439130.v896959.v574918.v599770
        w439130.v896959.v574918.v604374).v712382 (by simp))
      ((w814938 _ w439130.v896959.v574918.v641011 w439130.v896959.v574918.w277002).v712382 (by simp)) b hb
    have w674330 : w502878 ({w439130.v896959.v574918.v641011} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v599770 = 0 :=
        by simp [w502878]
    have w399631 : w502878 ({w439130.v896959.v574918.v641011} : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v641011 = 1 :=
        by simp [w502878]
    rw [w674330, w399631, ← hg] at h
    rw [eT]
    push_cast at h ⊢
    nlinarith
  · refine w606670.2 fun b hb => ?_
    have h := hB {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.v599770, w439130.v896959.v574918.v641011}ᶜ
        0 0 ((w814938 _ w439130.v896959.v574918.v599770 w439130.v896959.v574918.v604374).v712382 (by simp))
      ((w814938 _ w439130.v896959.v574918.v641011 w439130.v896959.v574918.w277002).v712382 (by simp)) b hb
    have w674330 : w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.v599770,
        w439130.v896959.v574918.v641011}ᶜ : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v599770 = 0 := by simp [w502878]
    have w399631 : w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.v599770,
        w439130.v896959.v574918.v641011}ᶜ : Finset (w439130.v896959.v574918 r)) w439130.v896959.v574918.v641011 = 0 := by simp [w502878]
    rw [w674330, w399631] at h
    push_cast at h
    linarith

theorem w579447 (p : ℕ) [Fact p.Prime] (r m g : ℕ)
    (w300491 w670035 : v129527 (w702044 p) (w732678 r m))
    (h : (w426601 p _ r m w439130.v896959.v574918.v599770 * w426601 p _ r m w439130.v896959.v574918.v641011) ^ g * w300491 =
      (w426601 p _ r m w439130.v896959.v574918.v599770 * w426601 p _ r m w439130.v896959.v574918.v641011) ^ g * w670035) : w300491
          = w670035 := by
  refine mul_left_cancel₀ (pow_ne_zero _ (mul_ne_zero ?_ ?_)) h <;>
    simp [w125770, X_ne_zero]

private theorem w997423 {r : ℕ} (y : w439130.v896959.v574918 r) :
    (1 : w439130.v896959.v574918 r → ℝ) y ≤ w502878 {w439130.v896959.v574918.v604374} y + w502878 {w439130.v896959.v574918.w277002} y + w502878
        {w439130.v896959.v574918.v599770} y + w502878 {w439130.v896959.v574918.v641011} y +
      w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002, w439130.v896959.v574918.v599770, w439130.v896959.v574918.v641011}ᶜ) y :=
          by
  simp only [w502878, Pi.one_apply, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem w812171 {r : ℕ} (y : w439130.v896959.v574918 r) :
    w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002} : Finset (w439130.v896959.v574918 r)) y ≤ w502878
        {w439130.v896959.v574918.v604374} y + w502878 {w439130.v896959.v574918.w277002} y := by
  simp only [w502878, Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all

private theorem w940071 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : v174850 dep) :
    v957260 p (ω₁ + ω₂) a = v957260 p ω₁ a + v957260 p ω₂ a := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by simp only [Pi.add_apply]; ring

theorem w503740 (p : ℕ) [Fact p.Prime] (r s l m : ℕ)
    (w300491 : v129527 (w702044 p) (w732678 r m)) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l)
    (h₁ : w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v604374}) ((w439130.v896959.w355979 m * (l +
        s) : ℕ) : ℝ))
    (h₂ : w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.w277002}) ((w439130.v896959.w355979 m * (l +
        s) : ℕ) : ℝ))
    (h₃ : w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v599770}) ((w439130.v896959.w355979 m * (l + 2
        * s * r) : ℕ) : ℝ))
    (h₄ : w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v641011}) ((w439130.v896959.w355979 m * (l + 2 *
        s * r) : ℕ) : ℝ))
    (h₅ : w300491 ∈ w271546 p (w732678 r m) _ (w502878 ({w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002,
        w439130.v896959.v574918.v599770, w439130.v896959.v574918.v641011}ᶜ)) 0) :
    w300491 ∈ w271546 p (w732678 r m) _ 1 (((r + 1) * (2 * w439130.v896959.w355979 m * (l + s)) : ℕ) : ℝ) ∧
      w300491 ∈ w271546 p (w732678 r m) _ (w502878 {w439130.v896959.v574918.v604374, w439130.v896959.v574918.w277002}) ((2 *
          w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ) := by
  have hA : w439130.v896959.w355979 m * (l + s) + w439130.v896959.w355979 m * (l + s) + w439130.v896959.w355979 m * (l
      + 2 * s * r) + w439130.v896959.w355979 m * (l + 2 * s * r) ≤
      (r + 1) * (2 * w439130.v896959.w355979 m * (l + s)) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
    have key : 2 * s + 1 + l' + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
      ring_nf; nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * w439130.v896959.w355979 m) key]
  refine ⟨w606670.2 fun a ha => ?_, w606670.2 fun a ha => ?_⟩
  · have hm := w946431 (p := p) w997423 a
    simp only [← Pi.add_def, w940071] at hm
    have hA' : ((w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ) + ((w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ)
        +
        ((w439130.v896959.w355979 m * (l + 2 * s * r) : ℕ) : ℝ) + ((w439130.v896959.w355979 m * (l + 2 * s * r)
            : ℕ) : ℝ) ≤
        (((r + 1) * (2 * w439130.v896959.w355979 m * (l + s)) : ℕ) : ℝ) := by exact_mod_cast hA
    linarith [w606670.1 h₁ a ha, w606670.1 h₂ a ha, w606670.1 h₃ a ha, w606670.1 h₄ a ha,
      w606670.1 h₅ a ha]
  · have hm := w946431 (p := p) w812171 a
    simp only [← Pi.add_def, w940071] at hm
    have hA' : ((w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ) + ((w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ)
        =
        ((2 * w439130.v896959.w355979 m * (l + s) : ℕ) : ℝ) := by push_cast; ring
    linarith [w606670.1 h₁ a ha, w606670.1 h₂ a ha]

end w403962.w278415
