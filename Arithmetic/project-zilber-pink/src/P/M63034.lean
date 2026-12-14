import P.M04302
import P.M29242

set_option autoImplicit false
noncomputable section
namespace w299695.w645653
open Matrix Finset w230523.N MvPolynomial

theorem v485831 (q C : ℤ) {k : ℕ} (hk : k ≠ 0) :
    ∃ r : ℤ, r ∣ q ∧ q ∣ C * r ^ k ∧ ∀ t, q ∣ C * t ^ k → r ∣ t := by
  let I : Ideal ℤ :=
    { carrier := {t | q ∣ C * t ^ k}
      add_mem' := fun {a b} ha hb => by
        obtain ⟨g, a', b', hab, rfl, rfl⟩ : ∃ g a' b' : ℤ, IsCoprime a' b' ∧ a = g * a' ∧ b = g * b' := by
          obtain ⟨a', b', h1, h2, h3⟩ := extract_gcd a b
          exact ⟨_, a', b', (gcd_isUnit_iff _ _).1 h3, h1, h2⟩
        obtain ⟨x, y, e⟩ := hab.pow (m := k) (n := k)
        have : q ∣ C * g ^ k := by
          convert dvd_add (Dvd.dvd.mul_left ha x) (Dvd.dvd.mul_left hb y) using 1
          rw [mul_pow, mul_pow]; linear_combination -C * g ^ k * e
        show q ∣ _
        rw [← mul_add, mul_pow, ← mul_assoc]; exact this.mul_right _
      zero_mem' := by simp [hk]
      smul_mem' := fun c a ha => by
        show q ∣ _
        rw [smul_eq_mul, mul_pow, mul_left_comm]; exact Dvd.dvd.mul_left ha _ }
  refine ⟨Submodule.IsPrincipal.generator I, (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ?_,
    Submodule.IsPrincipal.generator_mem I, fun t ht => (Submodule.IsPrincipal.mem_iff_generator_dvd I).1 ht⟩
  exact (dvd_pow_self q hk).mul_left C

section Size
variable {σ : Type} {N : ℕ}

def w317680 (N k : ℕ) (p : MvPolynomial σ ℤ) : Prop := w117227 k ((N + 4) ^ k) p

theorem w317680.mono {a b : ℕ} {p : MvPolynomial σ ℤ} (h : w317680 N a p) (hab : a ≤ b) : w317680 N b p :=
  w117227.mono h hab (Nat.pow_le_pow_right (by omega) hab)
theorem w317680.X (i : σ) : w317680 N 1 (X i) := (w117227.X i).mono le_rfl (by rw [pow_one]; omega)
theorem w317680.v122109 : w317680 N 0 (1 : MvPolynomial σ ℤ) := w117227.v122109
theorem w317680.mul {a b : ℕ} {p q : MvPolynomial σ ℤ} (hp : w317680 N a p) (hq : w317680 N b q) : w317680 N (a + b) (p * q) :=
  (w117227.mul hp hq).mono le_rfl (pow_add _ _ _).ge
theorem w317680.v121055 {a : ℕ} {p q : MvPolynomial σ ℤ} (hp : w317680 N a p) (hq : w317680 N a q) : w317680 N (a + 1) (p - q) :=
  (w117227.v121055 hp hq).mono (by omega) (by rw [pow_succ]; nlinarith [Nat.zero_le ((N + 4) ^ a)])
theorem w317680.v078602 {ι : Type} [Fintype ι] {a j : ℕ} {p : ι → MvPolynomial σ ℤ} (hj : Fintype.card ι ≤ N ^ j)
    (h : ∀ i, w317680 N a (p i)) : w317680 N (a + j) (∑ i, p i) :=
  (w117227.v078602 univ fun i _ => h i).mono (by omega) (by
    rw [sum_const, smul_eq_mul, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (hj.trans (Nat.pow_le_pow_left (by omega) _)))
theorem w317680.small {k : ℕ} {p : MvPolynomial σ ℤ} (h : w317680 N k p) (hk : k ≤ 2 * N + 9) :
    w117227 ((N + 4) * (2 * N + 9)) (2 ^ ((N + 4) * (2 * N + 9))) p :=
  w117227.mono (h.mono hk) (Nat.le_mul_of_pos_left _ (by omega))
    (by rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)

variable {n : Type} [Fintype n] [DecidableEq n] {a b : ℕ} {P Q : Matrix n n (MvPolynomial σ ℤ)}

def w642718 (k : ℕ) (P : Matrix n n (MvPolynomial σ ℤ)) : Prop := ∀ i j, w317680 (Fintype.card n) k (P i j)

omit [DecidableEq n] in
theorem w642718.mul (hP : w642718 a P) (hQ : w642718 b Q) : w642718 (a + b + 1) (P * Q) := fun i j =>
  w317680.v078602 (pow_one _).ge fun k => (hP i k).mul (hQ k j)
omit [DecidableEq n] in
theorem w642718.v121055 (hP : w642718 a P) (hQ : w642718 a Q) : w642718 (a + 1) (P - Q) := fun i j => (hP i j).v121055 (hQ i j)
omit [DecidableEq n] in
theorem w642718.trace (hP : w642718 a P) : w317680 (Fintype.card n) (a + 1) P.trace := w317680.v078602 (pow_one _).ge fun k => hP k k
theorem w642718.v062926 {e : n × n → Matrix n n (MvPolynomial σ ℤ)} (he : ∀ p, w642718 1 (e p)) (hP : w642718 a P) :
    w642718 (a + 4) (P - v361912 e P) := fun i j => by
  refine ((hP i j).mono (by omega : a ≤ a + 1 + 2)).v121055 ?_
  rw [v361912, Matrix.sum_apply]
  exact w317680.v078602 (by simp [sq]) fun p => (hP p.1 p.2).mul (he p i j)
theorem w642718.pow (hP : w642718 1 P) (k : ℕ) : w642718 (2 * k) (P ^ k) := by
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    split_ifs
    exacts [w317680.v122109, w117227.v665726 _ _]
  | succ k ih => rw [pow_succ]; exact ih.mul hP
theorem w642718.det (hP : w642718 1 P) : w317680 (Fintype.card n) (2 * Fintype.card n) P.det :=
  (w117227.det hP).mono (by omega) (by
    rw [pow_one, two_mul, pow_add]
    exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)))

end Size

variable {n : Type} [Fintype n] [DecidableEq n]

def w219224 (N : ℕ) : ℕ := w236842 ((N * N + (N * N + 3)) * (N * N) + 1) ((N + 4) * (2 * N + 9))

theorem spec {e b : n × n → Matrix n n ℤ} {u x a : Matrix n n ℤ} {q : ℤ} (hu : IsCoprime u.det q)
    (hl : ∀ p p', e p * e p' - e p' * e p = v361912 e (e p * e p' - e p' * e p)) (hb : ∀ p, b p = v361912 e (b p))
    (hn : ∀ p i j, q ∣ (u * e p - b p * u) i j) (hx : x = v361912 e x) (ha : a = v361912 e a) :
    ((∀ p, q ∣ (e p * x).trace) →
      q ∣ (2 ^ w219224 (Fintype.card n)).factorial * (u * (a * x - x * a)).trace ^ w219224 (Fintype.card n)) ∧
    ((∀ p i j, q ∣ (e p * x - x * e p) i j) → (∀ i j, q ∣ (x ^ Fintype.card n) i j) →
      q ∣ (2 ^ w219224 (Fintype.card n)).factorial * (u * x).trace ^ w219224 (Fintype.card n)) := by
  obtain ⟨v, v', w573381⟩ := hu
  let μ := (n × n) ⊕ (n × n) ⊕ Fin 3
  let σ := Option (μ × n × n)
  let D : μ → Matrix n n ℤ := Sum.elim e (Sum.elim b ![u, x, a])
  let V : μ → Matrix n n (MvPolynomial σ ℤ) := fun k => of fun i j => X (some (k, i, j))
  have hV : ∀ k, w642718 1 (V k) := fun k i j => w317680.X _
  let pt : σ → ℤ := fun o => o.elim v fun p => D p.1 p.2.1 p.2.2
  let φ : MvPolynomial σ ℤ →+* ℤ := (aeval pt).toRingHom
  have hφ : ∀ k, φ.mapMatrix (V k) = D k := fun k => Matrix.ext fun i j => aeval_X pt _
  have tr : ∀ {A : Type} [CommRing A] (ψ : MvPolynomial σ ℤ →+* A) (P : Matrix n n (MvPolynomial σ ℤ)),
      ψ P.trace = (ψ.mapMatrix P).trace := fun ψ P => by simp [Matrix.trace]
  have main : ∀ f k, w317680 (Fintype.card n) k f → k ≤ 2 * Fintype.card n + 9 →
      (∀ (ψ : MvPolynomial σ ℤ →+* ℂ) (N : Submodule ℂ (Matrix n n ℂ)),
        (∀ E k, w317680 (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0) →
        (∀ P k, w642718 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0) →
        (∀ w ∈ N, w ∈ Submodule.span ℂ (Set.range fun p => ψ.mapMatrix (V (.inl p)))) →
        (∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) → IsUnit (ψ.mapMatrix (V (.inr (.inr 0)))).det →
        (∀ a ∈ N, ∃ b ∈ N, ψ.mapMatrix (V (.inr (.inr 0))) * a = b * ψ.mapMatrix (V (.inr (.inr 0)))) →
        ψ.mapMatrix (V (.inr (.inr 1))) ∈ N → ψ.mapMatrix (V (.inr (.inr 2))) ∈ N → ψ f = 0) →
      q ∣ (2 ^ w219224 (Fintype.card n)).factorial * φ f ^ w219224 (Fintype.card n) := fun f k hf hk H => by
    obtain ⟨c, c0, c1, c2⟩ := w548328 _ {E | w117227 _ _ E ∧ q ∣ φ E} f (fun E hE => hE.1) (hf.small hk) fun z hz => by
      let ψ : MvPolynomial σ ℤ →+* ℂ := (aeval z).toRingHom
      have t1 : ∀ E k, w317680 (Fintype.card n) k E → k ≤ 2 * Fintype.card n + 9 → q ∣ φ E → ψ E = 0 :=
        fun E k h1 h2 h3 => hz E ⟨h1.small h2, h3⟩
      have t2 : ∀ P k, w642718 k P → k ≤ 2 * Fintype.card n + 9 → (∀ i j, q ∣ φ.mapMatrix P i j) → ψ.mapMatrix P = 0 :=
        fun P k h1 h2 h3 => Matrix.ext fun i j => t1 _ k (h1 i j) h2 (h3 i j)
      have w823203 : ∀ P k, w642718 k P → k ≤ 4 → φ.mapMatrix P = v361912 e (φ.mapMatrix P) →
          ψ.mapMatrix P ∈ v050344 fun p => ψ.mapMatrix (V (.inl p)) := fun P k h1 h2 h3 => by
        have := t2 _ _ (w642718.v062926 (fun p => hV (.inl p)) h1) (by omega) fun i j => by
          rw [map_sub, w510541, show (fun p => φ.mapMatrix (V (.inl p))) = e from funext fun p => hφ _, ← h3, sub_self]
          exact dvd_zero q
        rwa [map_sub, w510541, sub_eq_zero] at this
      refine H ψ _ t1 t2 (fun w => w154429) (fun a ha b hb => w264280 ?_ (w154429 ha) (w154429 hb)) ?_
        (fun a ha => w218711 _ ?_ (w154429 ha)) (w823203 _ 1 (hV _) (by omega) (by rw [hφ]; exact hx))
        (w823203 _ 1 (hV _) (by omega) (by rw [hφ]; exact ha))
      · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
        simpa only [map_sub, map_mul] using w823203 _ _ (((hV (.inl p)).mul (hV (.inl p'))).v121055 ((hV (.inl p')).mul
          (hV (.inl p)))) le_rfl (by simp only [map_sub, map_mul, hφ]; exact hl p p')
      · have := t1 _ _ (((w317680.X none).mul (hV (.inr (.inr 0))).det).v121055 (w317680.v122109.mono (Nat.zero_le _))) (by omega)
          ⟨-v', by
            rw [map_sub, map_mul, map_one, RingHom.map_det, hφ, show φ (X none) = v from aeval_X pt _]
            change v * u.det - 1 = _
            linear_combination w573381⟩
        rw [map_sub, map_mul, map_one, RingHom.map_det, sub_eq_zero] at this
        exact IsUnit.of_mul_eq_one_right _ this
      · rintro _ ⟨p, rfl⟩
        refine ⟨_, w823203 _ 1 (hV (.inr (.inl p))) (by omega) (by rw [hφ]; exact hb p), ?_⟩
        have := t2 _ _ (((hV (.inr (.inr 0))).mul (hV (.inl p))).v121055 ((hV (.inr (.inl p))).mul
          (hV (.inr (.inr 0))))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact hn p)
        rwa [map_sub, map_mul, map_mul, sub_eq_zero] at this
    have hc : w236842 (Fintype.card σ) ((Fintype.card n + 4) * (2 * Fintype.card n + 9)) = w219224 (Fintype.card n) := by
      simp [w219224, σ, μ]
    rw [hc] at c1 c2
    exact (c2 pt q fun E hE => hE.2).trans (mul_dvd_mul_right
      (Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1))) _)
  constructor
  · intro h
    have := main _ _ ((hV (.inr (.inr 0))).mul (((hV (.inr (.inr 2))).mul (hV (.inr (.inr 1)))).v121055
      ((hV (.inr (.inr 1))).mul (hV (.inr (.inr 2)))))).trace (by omega) fun ψ N t1 _ sp lie u0 u1 hx' ha' => by
        simp only [tr, map_sub, map_mul]
        refine v761038 lie u0 u1 ha' hx' fun w hw => w418647 ?_ (sp w hw)
        rintro _ ⟨p, rfl⟩
        simpa only [tr, map_mul] using t1 _ _ ((hV (.inl p)).mul (hV (.inr (.inr 1)))).trace (by omega)
          (by simp only [tr, map_mul, hφ]; exact h p)
    simp only [tr, map_sub, map_mul, hφ] at this
    exact this
  · intro h h'
    have := main _ _ ((hV (.inr (.inr 0))).mul (hV (.inr (.inr 1)))).trace (by omega)
      fun ψ N _ t2 sp _ u0 u1 hx' _ => by
        simp only [tr, map_mul]
        refine w249014 u0 u1 hx' (fun w hw => sub_eq_zero.1 (w264280 (W := ⊥) ?_ (sp w hw)
          (Submodule.mem_span_singleton_self _))) ⟨Fintype.card n, ?_⟩
        · rintro _ ⟨p, rfl⟩ _ rfl
          simpa only [map_sub, map_mul, Submodule.mem_bot] using t2 _ _ (((hV (.inl p)).mul (hV (.inr (.inr 1)))).v121055
            ((hV (.inr (.inr 1))).mul (hV (.inl p)))) (by omega) (by simp only [map_sub, map_mul, hφ]; exact h p)
        · rw [← map_pow]
          exact t2 _ _ ((hV (.inr (.inr 1))).pow _) (by omega) (by simp only [map_pow, hφ]; exact h')
    simp only [tr, map_mul, hφ] at this
    exact this

def v122270 (N : ℕ) : ℕ := 2 ^ w219224 N + N + (w219224 N + 2) ^ 2

theorem v478784 {W : Submodule ℚ (Matrix n n ℚ)} {U δ q} (h : v724991 W U δ q) (q0 : q ≠ 0) {x} (hx : w729349 x ∈ W)
    (ht : ∀ w, w729349 w ∈ W → q ∣ (w * x).trace) : ∃ r, r ∣ q ∧ (∀ i j, r ∣ x i j) ∧
      (IsUnit r → q ∣ ((v122270 (Fintype.card n)).factorial * δ) ^ v122270 (Fintype.card n)) := by
  obtain ⟨e, e1, e2, w694113⟩ := v761929 W
  have w059037 : ∀ a b, w729349 a ∈ W → w729349 b ∈ W → w729349 (a * b - b * a) ∈ W := fun a b ha hb => by
    rw [map_sub, map_mul, map_mul]; exact h.lie _ ha _ hb
  choose b w747348 w583709 using fun u hu p => h.w831843 u hu _ (e1 p)
  have sp := fun r (hr : r ∣ q) u (hu : u ∈ U) a (ha : w729349 a ∈ W) =>
    spec (e := e) (x := x) (a := a) ((h.unit u hu).of_isCoprime_of_dvd_right hr)
      (fun p p' => e2 _ (w059037 _ _ (e1 p) (e1 p'))) (fun p => e2 _ (w747348 u hu p)) (fun p i j => hr.trans (w583709 u hu p i j))
      (e2 x hx) (e2 a ha)
  clear w747348 w583709
  have hK : w219224 (Fintype.card n) ≠ 0 := Nat.succ_ne_zero _
  have c1 : 2 ^ w219224 (Fintype.card n) ≤ v122270 (Fintype.card n) := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have c2 : Fintype.card n ≤ v122270 (Fintype.card n) := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have w915672 : (w219224 (Fintype.card n) + 2) ^ 2 ≤ v122270 (Fintype.card n) := Nat.le_add_left _ _
  have d1 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c1)
  have d2 := Int.natCast_dvd_natCast.2 (Nat.factorial_dvd_factorial c2)
  generalize w219224 (Fintype.card n) = K at *
  generalize v122270 (Fintype.card n) = c at *
  obtain ⟨w087246, a1, a2, a3⟩ := v485831 q (2 ^ K).factorial hK
  obtain ⟨w105579, w747348, w583709, w462446⟩ := v485831 w087246 δ one_ne_zero
  obtain ⟨w358612, f1, f2, w207706⟩ := v485831 w105579 (Fintype.card n).factorial one_ne_zero
  obtain ⟨w862949, g1, g2, w731638⟩ := v485831 w358612 (2 ^ K).factorial hK
  obtain ⟨w343697, w456038, w475049, w303567⟩ := v485831 w862949 δ one_ne_zero
  simp only [pow_one] at w583709 w462446 f2 w207706 w475049 w303567
  have s1 : ∀ p i j, w105579 ∣ (e p * x - x * e p) i j := fun p i j => w462446 _ (h.sep w087246 a1 _ (w059037 _ _ (e1 p) hx)
    (fun u hu => a3 _ ((sp q dvd_rfl u hu _ (e1 p)).1 fun p => ht _ (e1 p))) i j)
  obtain ⟨m, cc, m0, hm⟩ := h.w059037 w694113 hx
  have h3 : w358612 ∣ q := f1.trans (w747348.trans a1)
  have s2 : ∀ i j, w358612 ∣ (x ^ Fintype.card n) i j := fun i j => w207706 _ (w042991 (fun p => e2 _ (e1 p))
    (ne_zero_of_dvd_ne_zero q0 (w747348.trans a1)) (fun p => e2 _ (w059037 _ _ hx (e1 p))) s1 m0 hm i j)
  refine ⟨w343697, w456038.trans (g1.trans h3), fun i j => w303567 _ (h.sep w862949 (g1.trans h3) x hx (fun u hu => w731638 _
    ((sp w358612 h3 u hu x hx).2 (fun p i j => f1.trans (s1 p i j)) s2)) i j), fun hu => ?_⟩
  have w748634 : w862949 ∣ δ := (hu.dvd_mul_right).1 w475049
  have w823203 : w358612 ∣ c.factorial * δ ^ K := g2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd w748634 _))
  have t1 : w087246 ∣ δ * (c.factorial * (c.factorial * δ ^ K)) := w583709.trans (mul_dvd_mul_left _ (f2.trans (mul_dvd_mul d2 w823203)))
  refine (a2.trans (mul_dvd_mul d1 (pow_dvd_pow_of_dvd t1 _))).trans ?_
  rw [show (c.factorial : ℤ) * (δ * (c.factorial * (c.factorial * δ ^ K))) ^ K =
    (c.factorial : ℤ) ^ (2 * K + 1) * δ ^ (K * K + K) by ring, mul_pow]
  exact mul_dvd_mul (pow_dvd_pow _ (by nlinarith)) (pow_dvd_pow _ (by nlinarith))

theorem v044035 (W : Submodule ℚ (Matrix n n ℚ)) (δ : ℤ) (k : ℕ) : ∀ U q x, q.natAbs = k → v724991 W U δ q → q ≠ 0 →
    w729349 x ∈ W → (∀ w, w729349 w ∈ W → q ∣ (w * x).trace) →
    ∀ i j, q ∣ ((v122270 (Fintype.card n)).factorial * δ) ^ v122270 (Fintype.card n) * x i j := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro U q x hk h q0 hx ht i j
    obtain ⟨r, ⟨q', rfl⟩, r2, w080042⟩ := v478784 h q0 hx ht
    by_cases hr : IsUnit r
    · exact (w080042 hr).mul_right _
    choose y hy using r2
    obtain rfl : x = r • of y := Matrix.ext hy
    have w575353 : r ≠ 0 := left_ne_zero_of_mul q0
    have w522939 : q' ≠ 0 := right_ne_zero_of_mul q0
    have lt : q'.natAbs < k := by
      rw [← hk, Int.natAbs_mul]
      have := mt Int.isUnit_iff_natAbs_eq.2 hr
      have := Int.natAbs_pos.2 w575353
      have := Int.natAbs_pos.2 w522939
      nlinarith [show 2 ≤ r.natAbs by omega]
    have := ih _ lt _ q' (of y) rfl (h.mono (dvd_mul_left q' r)) w522939
      (by rwa [w210580, Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 w575353)] at hx)
      (fun w hw => by
        have := ht w hw
        rwa [mul_smul_comm, trace_smul, smul_eq_mul, mul_dvd_mul_iff_left w575353] at this) i j
    rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
    exact mul_dvd_mul_left r this

end w299695.w645653
