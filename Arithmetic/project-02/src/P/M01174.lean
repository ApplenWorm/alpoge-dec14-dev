import P.M30599
import P.M71715

noncomputable section

open MvPolynomial w439130.V.w618655
open scoped LaurentSeries

namespace w439130.w705092.w494574.w911996
open w541206 w541206.v228379.w429976

section Sequence
variable {A : Type} [CommRing A]

private def w023537 (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) : A :=
  if j < 4 * g + 2 ∨ g = 0 then v j else
    w023537 g F v (2 * g) * w023537 g F v (j - 2 * g) -
      ∑ l : Fin j, (F (2 * g) * F (j - 2 * g)).coeff (-((l : ℕ) : ℤ)) * w023537 g F v l
termination_by j
decreasing_by all_goals omega

private def w667068 {B : Type} [CommRing B] (ρ : A →+* B) : A⸨X⸩ →+* B⸨X⸩ where
  toFun y := y.map ρ
  map_one' := HahnSeries.map_one ρ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (ρ : A →ₙ+* B)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private theorem w977366 {B : Type} [CommRing B] (ρ : A →+* B) (y z : A⸨X⸩) (n : ℤ) :
    (y.map ρ * z.map ρ).coeff n = ρ ((y * z).coeff n) := by
  change (w667068 ρ y * w667068 ρ z).coeff n = _
  rw [← map_mul]
  exact HahnSeries.map_coeff _ _ _

private theorem w999531 {y z : A⸨X⸩} {a b : ℤ}
    (hy : ∀ n < a, y.coeff n = 0) (hz : ∀ n < b, z.coeff n = 0) : ∀ n < a + b, (y * z).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun w842588 hij => ?_
  simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hij
  rcases lt_or_ge w842588.1 a with h | h
  · rw [hy _ h, zero_mul]
  · rw [hz _ (by omega), mul_zero]

private theorem w253250 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (h : j < 4 * g + 2 ∨ g = 0) :
    w023537 g F v j = v j := by
  rw [w023537.eq_1 g F v j]
  simp only [h, ↓reduceIte]

private theorem w735754 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hj : j < 4 * g + 2) :
    w023537 g F v j = v j :=
  w253250 F v (Or.inl hj)

private theorem w487102 {g j : ℕ} (F : ℕ → A⸨X⸩) (v : ℕ → A) (hg : 0 < g) (hj : 4 * g + 2 ≤ j) :
    w023537 g F v j = w023537 g F v (2 * g) * w023537 g F v (j - 2 * g) -
      ∑ l ∈ Finset.range j, (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * w023537 g F v l := by
  have h : ¬(j < 4 * g + 2 ∨ g = 0) := by omega
  rw [w023537.eq_1 g F v j]
  simp only [h, ↓reduceIte]
  rw [Fin.sum_univ_eq_sum_range (fun l => (F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ)) * w023537 g F v l) j]

private theorem w990919 {B : Type} [CommRing B] (ρ : A →+* B) (g : ℕ) (F : ℕ → A⸨X⸩) (v : ℕ → A) (j : ℕ) :
    ρ (w023537 g F v j) = w023537 g (fun i => (F i).map ρ) (ρ ∘ v) j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases h : j < 4 * g + 2 ∨ g = 0
    · rw [w253250 _ _ h, w253250 _ _ h]
      rfl
    · have hg : 0 < g := by omega
      have hj : 4 * g + 2 ≤ j := by omega
      rw [w487102 _ _        hg hj, w487102 _ _ hg hj, map_sub, map_mul, map_sum,
        ih _ (by omega), ih _ (by omega)]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [map_mul, ih _ (Finset.mem_range.mp hl), w977366]

private theorem w413377 {g : ℕ} (C : w569116 A g) (hE : C.v307400) {a b : ℕ} (ha : a ≤ 4 * g + 1)
    (hb : b ≤ 4 * g + 1) (p : ℕ → A) : w494574.v080867 p (C.f a * C.f b) =
      ∑ l ∈ Finset.range (8 * g + 3), (C.f a * C.f b).coeff (-(l : ℤ)) * p l := by
  have w800715 : ∀ k : ℕ, ∀ n < -(k : ℤ), (C.f k).coeff n = 0 := fun k n hn => by
    have := hE k (n + k) (by omega)
    simpa [w569116.c] using this
  have w728137 := w999531 (w800715 a) (w800715 b)
  unfold w494574.v080867
  apply finsum_eq_sum_of_support_subset
  intro l hl
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h
  apply hl
  show (C.f a * C.f b).coeff (-(l : ℤ)) * p l = 0
  rw [w728137 _ (by omega), zero_mul]

private theorem w933487 (w149453 : v849713) {g : ℕ} (hg : 0 < g) (C : w569116 A g) (hC : C.v225906)
    (v : Fin (4 * g + 2) → A) :
    (∃ p, w494574.w884527 C p ∧ ∀ j, p j.1 = v j) ↔
      (w023537 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) 0 = 1 ∧
        (∀ j ∈ C.w658876, w023537 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) j = 0) ∧
        ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
          w023537 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) a *
            w023537 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0) b =
          w494574.v080867 (w023537 g C.f (fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0)) (C.f a * C.f b)) := by
  set w : ℕ → A := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with hw
  set q := w023537 g C.f w with hq
  constructor
  · rintro ⟨p, hp, w710571⟩
    obtain ⟨h0, w328243, hrec, hmul⟩ := ((w149453 A g C p hg hC).1).mp hp
    have hpq : ∀ j, p j = q j := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < 4 * g + 2
        · rw [hq, w735754 _ _ hj, hw]
          simp only [hj, ↓reduceDIte]
          exact w710571 ⟨j, hj⟩
        · rw [hrec j (by omega), hq, w487102 _ _ hg (by omega), ← hq, ih _ (by omega), ih _ (by omega)]
          congr 1
          exact Finset.sum_congr rfl fun l hl => by rw [ih _ (Finset.mem_range.mp hl)]
    have hpq' : p = q := funext hpq
    subst hpq'
    exact ⟨h0, w328243, fun a ha b hb => hmul a ha b hb⟩
  · rintro ⟨h0, w328243, hmul⟩
    refine ⟨q, ((w149453 A g C q hg hC).1).mpr ⟨h0, w328243, fun j hj => ?_, hmul⟩, fun j => ?_⟩
    · rw [hq, w487102 _ _ hg (by omega)]
    · rw [hq, w735754 _ _ j.2, hw]
      simp [j.2]


private theorem w507356 (ν : RingSeminorm A) (f : ℕ → A) (K : ℕ) :
    ν (∑ l ∈ Finset.range K, f l) ≤ ∑ l ∈ Finset.range K, ν (f l) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem w304877 (ν : RingSeminorm A) {x y : A} (c p : ℕ → A) {K s T : ℕ} (w941848 : s ≤ T)
    (hx : ν x ≤ 2 ^ T) (hy : ν y ≤ 2 ^ T) (hc : ∀ l < K, ν (c l) ≤ 2 ^ s) (hp : ∀ l < K, ν (p l) ≤ 2 ^ T) :
    ν (x * y - ∑ l ∈ Finset.range K, c l * p l) ≤ 2 ^ (2 * T + K) := by
  have w791868 : (2 : ℝ) ^ T * 2 ^ T = 2 ^ (2 * T) := by rw [← pow_add]; ring_nf
  have h1 : ν (x * y) ≤ 2 ^ (2 * T) :=
    (map_mul_le_mul ν x y).trans (w791868 ▸ mul_le_mul hx hy (apply_nonneg _ _) (by positivity))
  have h2 : ∑ l ∈ Finset.range K, ν (c l * p l) ≤ ∑ _l ∈ Finset.range K, (2 : ℝ) ^ (2 * T) := by
    refine Finset.sum_le_sum fun l hl => (map_mul_le_mul ν _ _).trans ?_
    have hl' := Finset.mem_range.1 hl
    calc ν (c l) * ν (p l) ≤ 2 ^ s * 2 ^ T := mul_le_mul (hc l hl') (hp l hl') (apply_nonneg _ _) (by positivity)
      _ = 2 ^ (s + T) := by rw [pow_add]
      _ ≤ 2 ^ (2 * T) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hK : ((K + 1 : ℕ) : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at hK
  calc ν (x * y - ∑ l ∈ Finset.range K, c l * p l)
      ≤ ν (x * y) + ν (∑ l ∈ Finset.range K, c l * p l) := map_sub_le_add ν _ _
    _ ≤ 2 ^ (2 * T) + K * 2 ^ (2 * T) := add_le_add h1 ((w507356 ν _ K).trans h2)
    _ = (K + 1) * 2 ^ (2 * T) := by ring
    _ ≤ 2 ^ K * 2 ^ (2 * T) := mul_le_mul_of_nonneg_right hK (by positivity)
    _ = 2 ^ (2 * T + K) := by rw [← pow_add, add_comm]

private theorem w029091 {g s : ℕ} (hg : 0 < g) (ν : RingSeminorm A) (F : ℕ → A⸨X⸩) (v : ℕ → A)
    (w573381 : ∀ j < 4 * g + 2, ν (v j) ≤ 2)
    (hc : ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F (2 * g) * F (j - 2 * g)).coeff (-(l : ℤ))) ≤ 2 ^ s) :
    ∀ n ≤ 8 * g + 2, ∀ j ≤ n, ν (w023537 g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
  have hbase : ∀ n j, j < 4 * g + 2 → ν (w023537 g F v j) ≤ 2 ^ ((s + 2) * 4 ^ n) := by
    intro n j hj
    rw [w735754 F v hj]
    refine (w573381 j hj).trans ?_
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((s + 2) * 4 ^ n) := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 (by positivity))
  intro n
  induction n with
  | zero =>
    intro _ j hj
    exact hbase 0 j (by omega)
  | succ n ih =>
    intro hn j hj
    have ih' := ih (by omega)
    have hmono : (s + 2) * 4 ^ n ≤ (s + 2) * 4 ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    rcases Nat.lt_or_ge n j with hjn | hjn
    · have hj1 : j = n + 1 := by omega
      subst hj1
      rcases Nat.lt_or_ge (n + 1) (4 * g + 2) with hlt | hle
      · exact hbase _ _ hlt
      rw [w487102 F v hg hle]
      have hA : s ≤ (s + 2) * 4 ^ n := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
      refine (w304877 ν           _ _ hA (ih' _ (by omega)) (ih' _ (by omega))
        (fun l _ => hc (n + 1) hn l) (fun l hl => ih' l (by omega))).trans
        (pow_le_pow_right₀ (by norm_num) ?_)
      have h4 : n < 4 ^ n := Nat.lt_pow_self (by norm_num)
      rw [pow_succ]
      nlinarith
    · exact (ih' j hjn).trans (pow_le_pow_right₀ (by norm_num) hmono)

end Sequence

private theorem w988879 {g : ℕ} (hg : 0 < g) :
    2 * ((ex (ex (ex^[20 * (9 * g + 3)] g)) + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ ex (w999382 g) + 1 := by
  have hsq := w751078 g
  have h1 := w196191 (ex^[20 * (9 * g + 3)] g)
  have h2 := w196191 (ex (ex^[20 * (9 * g + 3)] g))
  unfold w999382
  generalize ex^[20 * (9 * g + 3)] g = s0 at hsq h1 h2 ⊢
  generalize ex (ex s0) = x at h2 ⊢
  have hx : 16 * g + 8 ≤ x := by nlinarith
  have h4 : 4 ^ (8 * g + 2) ≤ 2 ^ x := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : x < 2 ^ x := Nat.lt_two_pow_self
  have hA : 2 * ((x + 2) * 4 ^ (8 * g + 2)) + (8 * g + 3) ≤ (x + 2) * 2 ^ (x + 2) := by
    have e : 2 ^ (x + 2) = 2 ^ x * 4 := by rw [pow_add]; norm_num
    rw [e]
    have h5 : (x + 2) * 4 ^ (8 * g + 2) ≤ (x + 2) * 2 ^ x := Nat.mul_le_mul_left _ h4
    have w911673 : x + 2 ≤ (x + 2) * 2 ^ x := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith
  have hB : (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) ^ (8 * x + 2) :=
    calc (x + 2) * 2 ^ (x + 2) ≤ (8 * x + 2) * (8 * x + 2) ^ (x + 2) :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
      _ = (8 * x + 2) ^ (x + 3) := by ring
      _ ≤ (8 * x + 2) ^ (8 * x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold ex
  omega

private theorem v708517 {g : ℕ} (hg : 0 < g) : 1 + (4 * g + 2) + (4 * g + 2) * (4 * g + 2) ≤ w531275 g := by
  have h := w024456 hg
  have h2 : (4 * g + 2) ^ 2 ≤ (4 * g + 2) ^ 2 * (2 * w999382 g + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  nlinarith

private theorem w104209 {σ S T : Type} [CommRing S] [CommRing T] (φ : S →+* T) (x : σ → S)
    (P : MvPolynomial σ ℤ) : φ (aeval x P) = aeval (φ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

theorem w758532 : w530677 := by
  intro hE w149453 g N S co hg hS hinj w734129
  classical
  obtain ⟨R, _, t, C, ht, w634210, hCS, hsurj, w465437, w700477⟩ := hE.w482450 g N S co hg hS w734129
  set γ : Option (Fin N ⊕ Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    fun o => o.elim (MvPolynomial.C t) (Sum.elim (fun p => MvPolynomial.C (C.v812463 co p)) X) with hγ
  have w765068 : Function.Surjective (aeval γ : MvPolynomial _ ℤ → MvPolynomial (Fin (4 * g + 2)) R) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      obtain ⟨Q, hQ⟩ := hsurj r
      refine ⟨rename (Option.map Sum.inl) Q, ?_⟩
      have hc : γ ∘ Option.map Sum.inl = (MvPolynomial.C ∘ fun o : Option (Fin N) => o.elim t (C.v812463 co)) := by
        funext o
        cases o <;> rfl
      rw [aeval_rename, ← hQ, w104209 MvPolynomial.C, hc]
      rfl
    | add P Q hP hQ =>
      obtain ⟨a, rfl⟩ := hP
      obtain ⟨b, rfl⟩ := hQ
      exact ⟨a + b, map_add _ _ _⟩
    | mul_X P j hP =>
      obtain ⟨a, rfl⟩ := hP
      exact ⟨a * X (some (Sum.inr j)), by simp [γ]⟩
  obtain ⟨ν, w563615, w545573, hlift⟩ := hE.norm.1 _ _ γ w765068
  have hF := w700477 _ MvPolynomial.C ν w563615 (w545573 none) (fun p => w545573 (some (Sum.inl p)))
  set F : ℕ → (MvPolynomial (Fin (4 * g + 2)) R)⸨X⸩ := fun j => (C.map MvPolynomial.C).f j with w517647
  obtain ⟨-, hy, -, -, -⟩ := hE.w236842 _ ν w563615
  set s0 := ex^[20 * (9 * g + 3)] g with hs0
  have w029106 : ∀ j ≤ 8 * g + 2, w488775 ν s0 (F j) := fun j hj =>
    (hy _ _ (hF j)).1 _ (w938894 g (by omega))
  have hpc : ∀ i ≤ 8 * g + 2, ∀ j ≤ 8 * g + 2, ∀ l : ℕ, ν ((F i * F j).coeff (-(l : ℤ))) ≤ 2 ^ ex (ex s0) :=
    fun i hi j hj l => (hy _ _ ((hy _ _ ((hy _ _ (w029106 i hi)).2.2.2.2.1 _ (w029106 j hj))).1 _
      (w196191 s0))).2.2.2.2.2 _ (by omega)
  set v₀ : ℕ → MvPolynomial (Fin (4 * g + 2)) R := fun j => if h : j < 4 * g + 2 then X ⟨j, h⟩ else 0 with hv₀
  set p := w023537 g F v₀ with hp
  have w573381 : ∀ j < 4 * g + 2, ν (v₀ j) ≤ 2 := fun j hj => by
    rw [show v₀ j = γ (some (Sum.inr ⟨j, hj⟩)) by simp [v₀, hj, γ]]
    exact w545573 _
  set T := (ex (ex s0) + 2) * 4 ^ (8 * g + 2) with hT
  have hpT : ∀ j ≤ 8 * g + 2, ν (p j) ≤ 2 ^ T :=
    w029091 hg ν F v₀ w573381 (fun j hj l => hpc _ (by omega) _ (by omega) l) _ le_rfl
  have w941848 : ex (ex s0) ≤ T := by
    exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have w354342 := w988879 hg
  rw [← hs0] at w354342
  set σ := ex (w999382 g) + 1 with hσ
  have w034121 : (2 : ℝ) ^ (2 * T + (8 * g + 3)) ≤ 2 ^ σ := pow_le_pow_right₀ (by norm_num) w354342
  have w996284 : (2 : ℝ) ^ T + 2 ^ T ≤ 2 ^ σ := by
    rw [← two_mul, ← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set eqn : Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)) → MvPolynomial (Fin (4 * g + 2)) R :=
    Sum.elim (fun _ => p 0 - 1) (Sum.elim (fun j => if (j : ℕ) ∈ S then p j else 0)
      fun w085426 => p w085426.1 * p w085426.2 - ∑ l ∈ Finset.range (8 * g + 3), (F w085426.1 * F w085426.2).coeff (-(l : ℤ)) * p l) with w572590
  have hbound : ∀ e, ν (eqn e) ≤ 2 ^ σ := by
    rintro (_ | j | ⟨a, b⟩)
    · refine (map_sub_le_add ν _ _).trans ?_
      have h1 : ν 1 ≤ 2 ^ T := w563615.trans (one_le_pow₀ (by norm_num))
      exact (add_le_add (hpT 0 (by omega)) h1).trans w996284
    · simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact (hpT _ (by omega)).trans ((le_add_of_nonneg_right (by positivity)).trans w996284)
      · rw [map_zero]; positivity
    · simp only [eqn, Sum.elim_inr]
      exact (w304877 ν _ _ w941848 (hpT _ (by omega)) (hpT _ (by omega))
        (fun l hl => hpc _ (by omega) _ (by omega) l) (fun l hl => hpT _ (by omega))).trans w034121
  have hQ : ∀ e, ∃ Q, v992012 (σ + 1) Q ∧ aeval γ Q = eqn e := fun e => hlift _ σ (hbound e)
  choose Q hQ using hQ
  have hP : ∀ e, ∃ P : MvPolynomial (Fin N ⊕ Fin (4 * g + 2)) ℤ, v992012 (w531275 g) P ∧
      ∀ (L : Type) [CommRing L] (x : Fin N ⊕ Fin (4 * g + 2) → L) (t' : L), (small g : L) * t' = 1 →
        aeval x P = (small g : L) ^ (σ + 1) * aeval (fun o => o.elim t' x) (Q e) := by
    intro e
    obtain ⟨P, hP1, hP2⟩ := hE.norm.2 _ (small g) _ (Q e) (hQ e).1
    refine ⟨P, ⟨hP1.1.trans ?_, hP1.2.trans (Nat.pow_le_pow_right two_pos ?_)⟩, fun L _ x t' ht' => hP2 L x t' ht'⟩
    all_goals exact w735485 hg
  choose P hPb hPe using hP
  have hcard : Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2))) ≤ w531275 g := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod, Fintype.card_fin]
    have := v708517 hg
    omega
  set eq := Fintype.equivFin (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
  refine ⟨fun k => if h : k.1 < Fintype.card (Unit ⊕ (Fin (4 * g + 2) ⊕ Fin (4 * g + 2) × Fin (4 * g + 2)))
    then P (eq.symm ⟨k.1, h⟩) else 0, fun k => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hPb _
    · exact ⟨by simp, by simp⟩
  intro L _ _ D v hD
  obtain ⟨w149565, hDE, hDN, w868476⟩ := hD
  have hs : (small g : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  obtain ⟨ρ, rfl⟩ := w465437 L D hs w149565 hDN w868476
  set ρ' : MvPolynomial (Fin (4 * g + 2)) R →+* L := MvPolynomial.eval₂Hom ρ v with w694965
  have w610867 : ρ t = (small g : L)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    simpa using congrArg ρ ht
  have w440662 : ρ' ∘ γ = fun o => o.elim (small g : L)⁻¹ (Sum.elim ((C.map ρ).v812463 co) v) := by
    funext o
    rcases o with _ | p | j
    · simp [γ, ρ', w610867]
    · simp [γ, ρ', w569116.v812463, w569116.c, w569116.map, HahnSeries.map_coeff]
    · simp [γ, ρ']
  have w036682 : ∀ e, aeval (Sum.elim ((C.map ρ).v812463 co) v) (P e) = 0 ↔ ρ' (eqn e) = 0 := by
    intro e
    rw [hPe e L _ _ (mul_inv_cancel₀ hs), ← w440662, ← w104209]
    erw [(hQ e).2]
    rw [mul_eq_zero]
    simp [hs]
  set w479769 : ℕ → L := fun j => if h : j < 4 * g + 2 then v ⟨j, h⟩ else 0 with w263956
  have w204204 : (fun i => (F i).map ρ') = (C.map ρ).f := by
    funext i
    ext n
    simp [F, ρ', w569116.map, HahnSeries.map_coeff]
  have w447984 : ρ' ∘ v₀ = w479769 := by
    funext j
    by_cases h : j < 4 * g + 2 <;> simp [v₀, w479769, h, ρ']
  have hpL : ∀ j, ρ' (p j) = w023537 g (C.map ρ).f w479769 j := fun j => by
    rw [hp, w990919, w204204, w447984]
  have w916902 : ∀ a b (n : ℤ), ρ' ((F a * F b).coeff n) = ((C.map ρ).f a * (C.map ρ).f b).coeff n := by
    intro a b n
    rw [← w977366, ← congrFun w204204 a, ← congrFun w204204 b]
  have w264725 : (∀ e, ρ' (eqn e) = 0) ↔ (w023537 g (C.map ρ).f w479769 0 = 1 ∧
      (∀ j ∈ (C.map ρ).w658876, w023537 g (C.map ρ).f w479769 j = 0) ∧ ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1,
        w023537 g (C.map ρ).f w479769 a * w023537 g (C.map ρ).f w479769 b =
          w494574.v080867 (w023537 g (C.map ρ).f w479769) ((C.map ρ).f a * (C.map ρ).f b)) := by
    have e1 : ρ' (eqn (Sum.inl ())) = w023537 g (C.map ρ).f w479769 0 - 1 := by simp [eqn, hpL]
    have e2 : ∀ j : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inl j))) =
        if (j : ℕ) ∈ S then w023537 g (C.map ρ).f w479769 j else 0 := fun j => by
      simp only [eqn, Sum.elim_inr, Sum.elim_inl]
      split_ifs <;> simp [hpL]
    have w694113 : ∀ a b : Fin (4 * g + 2), ρ' (eqn (Sum.inr (Sum.inr (a, b)))) =
        w023537 g (C.map ρ).f w479769 a * w023537 g (C.map ρ).f w479769 b -
          w494574.v080867 (w023537 g (C.map ρ).f w479769) ((C.map ρ).f a * (C.map ρ).f b) := fun a b => by
      rw [w413377 _ hDE (by omega) (by omega)]
      simp [eqn, hpL, w916902, map_sum]
    have w328243 : (C.map ρ).w658876 = S := w868476
    constructor
    · intro h
      refine ⟨sub_eq_zero.mp (e1 ▸ h _), fun j hj => ?_, fun a ha b hb => ?_⟩
      · have hj' : j < 4 * g + 2 := by have := (hS.2 j (w328243 ▸ hj)).2; omega
        have w839087 : j ∈ S := w328243 ▸ hj
        have := e2 ⟨j, hj'⟩
        rw [h] at this
        simp only [w839087, ↓reduceIte] at this
        exact this.symm
      · have := w694113 ⟨a, by omega⟩ ⟨b, by omega⟩
        rw [h] at this
        exact sub_eq_zero.mp this.symm
    · rintro ⟨h0, hgp, hab⟩ (_ | j | ⟨a, b⟩)
      · rw [e1, h0, sub_self]
      · rw [e2]
        split_ifs with hj
        · exact hgp _ (w328243 ▸ hj)
        · rfl
      · rw [w694113, hab _ (by omega) _ (by omega), sub_self]
  rw [← w933487 w149453 hg _ w149565 v] at w264725
  rw [← w264725]
  constructor
  · intro hk e
    have hi := (eq e).2
    have := hk ⟨_, hi.trans_le hcard⟩
    simp only [hi, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply] at this
    exact (w036682 e).1 this
  · intro hk k
    dsimp only
    split_ifs with h
    · exact (w036682 _).2 (hk _)
    · simp

end w439130.w705092.w494574.w911996
