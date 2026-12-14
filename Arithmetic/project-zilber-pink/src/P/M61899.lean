import P.M06295

set_option autoImplicit false
noncomputable section
namespace w581521.w568236
open Filter Matrix Nat
variable {R S n : Type} [CommRing R] [CommRing S] [Fintype n] [DecidableEq n] {m p : ℕ} {η : R →+* S} {h h' : R} {y z : S} {j : ℕ}

variable (p η h) in
def w878349 : ℕ → S → Prop
  | 0, _ => True
  | j + 1, y => ∃ r z, y = η r + p * z ∧ w878349 j (η h * z)
theorem w049727 (j : ℕ) : ∃ A : Subring S, (∀ y, y ∈ A ↔ w878349 p η h j y) ∧ (∀ r, η r ∈ A) ∧ ∀ y, η h * y ∈ A → p * y ∈ A := by
  induction j with
  | zero => exact ⟨⊤, fun _ => Iff.rfl, fun _ => trivial, fun _ _ => trivial⟩
  | succ j ih =>
    obtain ⟨A, a1, a2, a3⟩ := ih
    have c : ∀ r, ∃ r' z, η r = η r' + p * z ∧ η h * z ∈ A := fun r => ⟨r, 0, by simp, by simp⟩
    refine ⟨{ carrier := {y | ∃ r z, y = η r + p * z ∧ η h * z ∈ A}, mul_mem' := ?_, add_mem' := ?_, neg_mem' := ?_
              one_mem' := map_one η ▸ c 1, zero_mem' := map_zero η ▸ c 0 }, fun y => by simp only [w878349, ← a1]; rfl, c, ?_⟩
    · rintro _ _ ⟨r, y, rfl, s⟩ ⟨r', z, rfl, t⟩
      exact ⟨r * r', η r * z + y * (η r' + p * z), by rw [map_mul]; ring, by
        rw [mul_add, mul_left_comm, ← mul_assoc _ y]; exact add_mem (mul_mem (a2 r) t) (mul_mem s (add_mem (a2 r') (a3 z t)))⟩
    · rintro _ _ ⟨r, y, rfl, s⟩ ⟨r', z, rfl, t⟩
      exact ⟨r + r', y + z, by rw [map_add]; ring, mul_add (η h) y z ▸ add_mem s t⟩
    · rintro _ ⟨r, y, rfl, s⟩
      exact ⟨-r, -y, by rw [map_neg]; ring, mul_neg (η h) y ▸ neg_mem s⟩
    · rintro y ⟨r, z, e, s⟩
      exact ⟨0, y, by simp, e ▸ add_mem (a2 r) (a3 z s)⟩
variable (p η h j) in
def w628036 : Subring S := (w049727 (p := p) (η := η) (h := h) j).choose
theorem w310772 : y ∈ w628036 p η h j ↔ w878349 p η h j y := (w049727 j).choose_spec.1 y
theorem w025822 (r : R) : η r ∈ w628036 p η h j := (w049727 j).choose_spec.2.1 r
theorem w355233 {k : ℕ} (t : η h ^ k * y ∈ w628036 p η h j) : p ^ k * y ∈ w628036 p η h j := by
  induction k generalizing y with
  | zero => simpa using t
  | succ k ih =>
    rw [_root_.pow_succ', mul_assoc]
    exact (w049727 j).choose_spec.2.2 _ (mul_left_comm _ (η h) y ▸ ih (by rwa [← mul_assoc, ← _root_.pow_succ]))
theorem w071728 : y ∈ w628036 p η h (j + 1) ↔ ∃ r z, y = η r + p * z ∧ η h * z ∈ w628036 p η h j := by simp only [w310772, w878349]
theorem w550666 : p ^ j * y ∈ w628036 p η h j := by
  induction j generalizing y with
  | zero => exact w310772.2 trivial
  | succ j ih => exact w071728.2 ⟨0, p ^ j * y, by rw [map_zero]; ring, mul_left_comm _ (η h) y ▸ ih⟩
theorem w577109 (d : h ∣ h') (t : y ∈ w628036 p η h j) : y ∈ w628036 p η h' j := by
  obtain ⟨c, rfl⟩ := d
  induction j generalizing y with
  | zero => exact w310772.2 trivial
  | succ j ih =>
    obtain ⟨r, z, e, s⟩ := w071728.1 t
    exact w071728.2 ⟨r, z, e, by rw [map_mul, mul_right_comm]; exact mul_mem (ih s) (w025822 c)⟩
theorem w310336 (t : y ∈ w628036 p η h j) : ∃ r, (p : S) ^ j ∣ η h ^ j * y - η r := by
  induction j generalizing y with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨r, z, rfl, s⟩ := w071728.1 t
    obtain ⟨r', w, e⟩ := ih s
    exact ⟨h ^ (j + 1) * r + p * r', w, by simp only [map_add, map_mul, map_pow, map_natCast]; linear_combination p * e⟩
variable (p η) in
def w634662 (y : S) : Prop := ∃ h, ¬ (p : R) ∣ h ∧ ∀ j, η h * y ∈ w628036 p η h j
theorem w959006 (P : Prime (p : R)) {ι : Type} [Fintype ι] {y : ι → S} (t : ∀ i, w634662 p η (y i)) :
    ∃ h, ¬ (p : R) ∣ h ∧ ∀ i j, η h * y i ∈ w628036 p η h j := by
  choose h h1 h2 using t
  refine ⟨∏ i, h i, fun d => (P.exists_mem_finset_dvd d).elim fun i s => h1 i s.2, fun i j => ?_⟩
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem h (Finset.mem_univ i)
  rw [e, map_mul, mul_right_comm]
  exact mul_mem (w577109 ⟨c, rfl⟩ (h2 i j)) (w025822 c)
theorem w981416 (F : w727035 S) {A : Subring S} {k : ℕ} (l : ∀ z ∈ F.J k, z ∈ A) {u : Fin m → S} {a : (Fin m → ℕ) → S}
    (hu : ∀ i n, F.v078156 n * u i ^ n ∈ A) (ha : ∀ I, a I ∈ A) : F.S u a ∈ A := (F.w496833 u a k).exists.elim fun s t => by
  simpa using add_mem (l _ t) (sum_mem fun I (_ : I ∈ s) => show F.co I * (w727035.w097175 u I * a I) ∈ A by
    rw [← mul_assoc, w727035.co, w727035.w097175, ← Finset.prod_mul_distrib]; exact mul_mem (prod_mem fun i _ => hu i _) (ha I))
section
variable (P : Prime (p : R)) (g : IsRegular (p : S)) (sat : ∀ r, (p : S) ∣ η r → (p : R) ∣ r)
include g sat
theorem w054314 (k : ℕ) (r : R) (t : (p : S) ^ k ∣ η r) : (p : R) ^ k ∣ r := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ := sat r ((dvd_pow_self _ k.succ_ne_zero).trans t)
    obtain ⟨w, e⟩ := t
    rw [_root_.pow_succ']
    exact mul_dvd_mul_left _ (ih r ⟨w, g.1 (by simpa only [map_mul, map_natCast, _root_.pow_succ', mul_assoc] using e)⟩)
include P
theorem w634662.v964276 {r : R} (t : w634662 p η (η r + p * y)) : w634662 p η y := by
  obtain ⟨h, h1, h2⟩ := t
  refine ⟨h * h, fun d => (P.dvd_or_dvd d).elim h1 h1, fun j => w577109 (dvd_mul_right h h) ?_⟩
  obtain ⟨r', z, e, s⟩ := w071728.1 (h2 (j + 1))
  obtain ⟨c, k⟩ := sat (r' - h * r) ⟨η h * y - z, by rw [map_sub, map_mul]; linear_combination -e⟩
  rw [map_mul, mul_assoc, show η h * y = η c + z from g.1 (by
    have := congrArg η k
    simp only [map_sub, map_mul, map_natCast] at this ⊢
    linear_combination e + this), mul_add]
  exact add_mem (mul_mem (w025822 h) (w025822 c)) s
open Polynomial in
theorem w679671 [IsAddTorsionFree R] (inj : Function.Injective η) (hs : ∀ s : S, (∀ k, (p : S) ^ k ∣ s) → s = 0) (h0 : ¬ (p : R) ∣ h)
    (u : IsUnit (η h)) (den : ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r) {Q : R[X]} (q0 : Q ≠ 0) (q : Q.eval₂ η y = 0) :
    w634662 p η y := by
  induction n : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
  have d0 : Q.natDegree ≠ 0 := fun e => q0 (by
    rw [eq_C_of_natDegree_eq_zero e, eval₂_C] at q
    rw [eq_C_of_natDegree_eq_zero e, inj (q.trans (map_zero η).symm), map_zero])
  by_cases c : Q.derivative.eval₂ η y = 0
  · exact ih _ (n ▸ natDegree_derivative_lt d0) (mt natDegree_eq_zero_of_derivative_eq_zero d0) c rfl
  obtain ⟨a, v, a1, a2⟩ : ∃ a v, Q.derivative.eval₂ η y = p ^ a * v ∧ ¬ (p : S) ∣ v :=
    ⟨_, (FiniteMultiplicity.not_iff_forall.not_right.2 (mt (hs _) c)).exists_eq_pow_mul_and_not_dvd⟩
  obtain ⟨k, r, w, e⟩ : ∃ k r w, η h ^ k * y = η r + p ^ (a + 1) * w := by
    induction a + 1 with
    | zero => exact ⟨0, 0, y, by simp⟩
    | succ b ih =>
      obtain ⟨k, r, w, e⟩ := ih
      obtain ⟨k', r', w', e'⟩ := den w
      exact ⟨k + k', h ^ k' * r + p ^ b * r', w', by
        simp only [map_add, map_mul, map_pow, map_natCast]; linear_combination η h ^ k' * e + p ^ b * e'⟩
  obtain ⟨U, hU⟩ : ∃ U : R[X], ∃ N, ∀ z : S[X], U.eval₂ (C.comp η) (C (η h ^ k) * z - C (η r)) = C (η h) ^ N * Q.eval₂ (C.comp η) z :=
    ⟨(Q.scaleRoots (h ^ k)).comp (X + C r), k * Q.natDegree, fun z => by
      rw [eval₂_comp, eval₂_add, eval₂_X, eval₂_C, RingHom.comp_apply, sub_add_cancel, pow_mul, ← map_pow C, ← map_pow η]
      exact scaleRoots_eval₂_mul (C.comp η) z (h ^ k)⟩
  obtain ⟨N, hU⟩ := hU
  have b := hU X
  rw [← divX_mul_X_add U, ← divX_mul_X_add U.divX, show Q.eval₂ (C.comp η) X = Q.map η from rfl] at b
  generalize U.divX.divX = W, U.divX.coeff 0 = c₁, U.coeff 0 = c₀ at b
  have w277002 := congrArg (eval y) b
  have w747348 := congrArg (fun z => (derivative z).eval y) b
  have ev : (W.eval₂ (C.comp η) (C (η h ^ k) * X - C (η r))).eval y = W.eval₂ η (p ^ (a + 1) * w) := by
    rw [← coe_evalRingHom, hom_eval₂]; congr 1
    · ext; simp
    · simp [e]
  simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, RingHom.comp_apply, derivative_add, derivative_mul, derivative_sub,
    derivative_C, derivative_X, eval_add, eval_mul, eval_sub, eval_C, eval_X, ev, ← map_pow C, eval_map, derivative_map, q, a1, e,
    add_sub_cancel_left, eval_zero, eval_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one] at w277002 w747348
  generalize eval y (derivative _) = d at w747348
  obtain ⟨v₀, rfl⟩ := w054314 g sat a c₁ ((u.pow k).dvd_mul_right.1 ⟨η h ^ N * v - p * w * (d * (p ^ (a + 1) * w) +
    2 * W.eval₂ η (p ^ (a + 1) * w) * η h ^ k), by linear_combination w747348⟩)
  obtain ⟨c, rfl⟩ := w054314 g sat (a + (a + 1)) c₀ ⟨-((W.eval₂ η (p ^ (a + 1) * w) * p * w + η v₀) * w), by
    simp only [map_mul, map_pow, map_natCast] at w277002; linear_combination w277002⟩
  simp only [map_mul, map_pow, map_natCast] at w277002 w747348
  have v0 : ¬ (p : R) ∣ v₀ := fun ⟨t, s⟩ => a2 ((u.pow N).dvd_mul_left.1 ⟨w * (d * (p ^ (a + 1) * w) +
    2 * W.eval₂ η (p ^ (a + 1) * w) * η h ^ k) + η t * η h ^ k, (g.pow a).1 (by
      simp only [s, map_mul, map_natCast] at w747348 ⊢; linear_combination -w747348)⟩)
  have f : ∀ j, η v₀ * w ∈ w628036 p η (v₀ ^ (W.natDegree + 2)) j := fun j => by
    induction j with
    | zero => exact w310772.2 trivial
    | succ j ih =>
      refine w071728.2 ⟨-c, -(W.eval₂ η (p ^ (a + 1) * w) * (w * w)), (g.pow (a + (a + 1))).1 (by
        simp only [map_neg]; linear_combination w277002), ?_⟩
      rw [mul_neg, map_pow, pow_add (η v₀), mul_mul_mul_comm, ← scaleRoots_eval₂_mul, sq (η v₀), mul_mul_mul_comm (η v₀),
        mul_left_comm (η v₀), eval₂_eq_sum]
      exact neg_mem (mul_mem (sum_mem fun i _ => mul_mem (w025822 _) (pow_mem (mul_mem (pow_mem (natCast_mem _ p) _) ih) _))
        (mul_mem ih ih))
  refine ⟨v₀ ^ (W.natDegree + 2) * h ^ k, fun t => (P.dvd_or_dvd t).elim (mt P.dvd_of_dvd_pow v0) (mt P.dvd_of_dvd_pow h0),
    fun j => w577109 (dvd_mul_right _ _) ?_⟩
  rw [map_mul, map_pow η h, mul_assoc, e, mul_add, mul_left_comm, map_pow, _root_.pow_succ (η v₀), mul_assoc _ _ w]
  exact add_mem (mul_mem (mul_mem (pow_mem (w025822 _) _) (w025822 _)) (w025822 _))
    (mul_mem (pow_mem (natCast_mem _ p) _) (mul_mem (pow_mem (w025822 _) _) (f j)))
end

open PowerSeries in
theorem w290733 {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K]
    [Fact p.Prime] [CharP O p] {F E : O⟦X⟧} {G : K⟦X⟧} {r : ℕ} (u : IsUnit (coeff r F))
    (e : F.map (algebraMap O K) * G = E.map (algebraMap O K)) {h : O} (h0 : h ≠ 0)
    (g : ∀ e, 0 < e → ∃ c, ∀ n, algebraMap O K h ^ (c + n / e) * coeff n G ∈ (algebraMap O K).range) :
    coeff 0 G ∈ (algebraMap O K).range := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_prime O
  obtain ⟨d, w, hw⟩ := IsDiscreteValuationRing.associated_pow_irreducible h0 hϖ.irreducible
  have i := IsFractionRing.injective O K
  have := charP_of_injective_algebraMap i p
  have q := Nat.lt_pow_self (n := r) (Fact.out (p := p.Prime)).one_lt
  obtain ⟨c, g⟩ := g (d * p ^ r + 1) (succ_pos _)
  choose H hH using fun n => mul_mem (pow_mem (RingHom.mem_range_self _ w.1) (c + n / (d * p ^ r + 1))) (g n)
  simp only [← mul_assoc, ← mul_pow, ← map_mul, mul_comm w.1, hw, map_pow] at hH
  have pr : Prime (C ϖ : O⟦X⟧) := by
    have := (Ideal.span_singleton_prime hϖ.1).2 hϖ
    refine (Ideal.span_singleton_prime fun e => hϖ.1 (by simpa using congrArg (coeff 0) e)).1 ?_
    convert RingHom.ker_isPrime (PowerSeries.map (Ideal.Quotient.mk (.span {ϖ}))) using 1
    ext f
    simp only [w727035.w285319, Ideal.mem_span_singleton]
    exact ⟨fun ⟨k, s⟩ n => ⟨_, s ▸ coeff_C_mul n k ϖ⟩, fun t => ⟨mk fun n => (t n).choose, PowerSeries.ext fun n => by
      rw [coeff_C_mul, coeff_mk, ← (t n).choose_spec]⟩⟩
  have k : rescale ϖ (F.map (iterateFrobenius O p r)) * mk (fun n => ϖ ^ (n - d * p ^ r * (n / (d * p ^ r + 1))) * H n ^ p ^ r) =
      C ϖ ^ (d * c * p ^ r) * rescale ϖ (E.map (iterateFrobenius O p r)) := PowerSeries.map_injective _ i (by
    have s : ∀ f : O⟦X⟧, (rescale ϖ (f.map (iterateFrobenius O p r))).map (algebraMap O K) =
        rescale (algebraMap O K ϖ) ((f.map (algebraMap O K)).map (iterateFrobenius K p r)) := fun f => by
      ext n; simp [coeff_rescale, iterateFrobenius_def]
    rw [map_mul, map_mul, s, s, ← e, map_mul, map_mul, mul_left_comm, map_pow, map_C, ← map_pow]
    congr 1; ext n
    have := (Nat.mul_le_mul_right _ (d * p ^ r).le_succ).trans (Nat.mul_div_le n (d * p ^ r + 1))
    rw [coeff_map, coeff_mk, coeff_C_mul, coeff_rescale, coeff_map, iterateFrobenius_def, map_mul, map_pow, map_pow, hH,
      mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc (_ ^ _), ← mul_assoc (_ ^ _), ← pow_add, ← pow_add]
    congr 2
    rw [add_mul, mul_add, mul_comm (n / _), ← mul_assoc, ← mul_assoc]; omega)
  have cf : ∀ (f : O⟦X⟧) n, emultiplicity (C ϖ) f ≤ emultiplicity ϖ (coeff n f) := fun f n =>
    emultiplicity_le_emultiplicity_iff.2 fun a ⟨k, s⟩ => ⟨coeff n k, by rw [s, ← map_pow, coeff_C_mul]⟩
  have := (le_emultiplicity_of_pow_dvd ⟨_, k⟩).trans ((emultiplicity_mul pr).trans_le (add_le_add (cf _ r) (cf _ 0)))
  rw [coeff_rescale, coeff_map, emultiplicity_mul hϖ, emultiplicity_of_isUnit_right hϖ.not_unit (u.map _),
    emultiplicity_pow_self_of_prime hϖ, coeff_mk, Nat.zero_sub, pow_zero, one_mul, emultiplicity_pow hϖ, add_zero] at this
  obtain ⟨z, hz⟩ : ϖ ^ (d * c) ∣ H 0 := pow_dvd_of_le_emultiplicity (by
    generalize emultiplicity ϖ (H 0) = a at this
    induction a with
    | top => exact le_top
    | coe a => norm_cast at this ⊢; nlinarith)
  refine ⟨z, mul_left_cancel₀ (pow_ne_zero (d * c) ((map_ne_zero_iff _ i).2 hϖ.1)) ?_⟩
  rw [← map_pow, ← map_mul, ← hz, hH, Nat.zero_div, add_zero, map_pow, pow_mul]

end w581521.w568236
