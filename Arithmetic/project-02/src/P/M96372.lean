import P.M46002
import P.M82821
import P.M87371
import P.M04867

section

section
open w403962.w393261
namespace w403962.w732699

open Matrix MvPolynomial
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : w882018 (Fin g) → k}

theorem w102574 (h : w282979 r e θ) {m : ℕ} (m0 : m ≠ 0)
    (a : w882018 (Fin g)) {l} (hl : l ∈ w429632 (Fin g)) :
    w880829 m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + w126535 a l)) • w880829 m e θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * w370593 _ (w560311 b) l = z := by
    obtain ⟨w, rfl⟩ := w894262.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, w841925 m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← w735552, w126535, w134191, dotProduct]⟩
  rw [Pi.smul_apply, w880829, w880829, smul_add, add_right_comm,
    h.w443008 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)),
      ← w506375 h z, ← h.add,
    ← hz]
  congr 2
  simp only [w735552, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

private theorem w440410 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : w227298 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, w569482 h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev w438208 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

private theorem w777548 {t : ℚ} : t ∈ w438208 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

private theorem w321287 {a : w882018 (Fin g)} :
    a ∈ w429632 (Fin g) ↔ (∀ i, a.1 i ∈ w438208) ∧ ∀ i, a.2 i ∈ w438208 := by
  simp only [w429632, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

private theorem w152404 {u v : Fin g → ℚ} (hu : ∀ i,
    u i ∈ w438208) (w573381 : ∀ i,
    v i ∈ w438208) : u ⬝ᵥ v ∈ w438208 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := w777548.1 (hu i)
    obtain ⟨y, hy⟩ := w777548.1 (w573381 i)
    exact w777548.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

private theorem w569491 {a b : w882018 (Fin g)} (ha : a ∈ w429632
    (Fin g))
    (hb : b ∈ w429632 (Fin g)) : w126535 a b ∈ w438208 :=
  sub_mem (w152404 (w321287.1 ha).1
    (w321287.1 hb).2) (w152404
    (w321287.1 ha).2 (w321287.1 hb).1)

private theorem w776716 {a : w882018 (Fin g)} (h : ∀ w ∈ w429632
    (Fin g), w126535 w a ∈ w438208) : a ∈ w429632 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ w438208 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine w321287.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [w126535] using h (0, Pi.single i 1) (w321287.2 ⟨fun _ =>
      zero_mem _, s i⟩)
  · simpa [w126535] using h (Pi.single i 1, 0) (w321287.2 ⟨s i, fun _ =>
      zero_mem _⟩)

private theorem w443337 (t : ℚ) (a b : w882018 (Fin g)) :
    w126535 (t • a) b = t * w126535 a b := by
  simp [w126535, mul_sub]

private theorem w699651 (t : ℚ) (a b : w882018 (Fin g)) :
    w126535 a (t • b) = t * w126535 a b := by
  simp [w126535, mul_sub]

private theorem w515237 (a a' b : w882018 (Fin g)) :
    w126535 (a + a') b = w126535 a b + w126535 a' b := by
  simp only [w126535, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

private theorem w582427 (a b : w882018 (Fin g)) :
    w126535 a b = -w126535 b a := by
  simp only [w126535, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

private theorem w009975 (b : w882018 (Fin g)) : w126535 0 b = 0 := by
  simp [w126535]

private theorem w097404 {M : ℕ} (hM : M ≠ 0) {u : w882018 (Fin g)}
    (hu : M • u ∈ w429632 (Fin g)) :
    ∃ b : v892385 (Fin g) M, u - w560311 b ∈ w429632 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ w438208 → ∃ j : Fin M, t - (j : ℚ) / M ∈ w438208 :=
    fun t ht => by
    obtain ⟨z, hz⟩ := w777548.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, w777548.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((w321287.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((w321287.1 hu).2 i)
  exact ⟨(b₁, b₂), w321287.2 ⟨h₁, h₂⟩⟩

section
variable (h : w282979 r e θ)
include h

private theorem w131145 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

private theorem w432707 (t : ℚ) : e t * e (-t) = 1 := by
  rw [← h.add, add_neg_cancel, w131145 h]

private theorem w931648 (t : ℚ) : e t ≠ 0 :=
  left_ne_zero_of_mul_eq_one (w432707 h t)

private theorem w290735 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [w131145 h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

private theorem w255976 (z : ℤ) (t : ℚ) :
    e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← w290735 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := w432707 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

private theorem w177575 {t : ℚ} (ht : t ∈ w438208) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := w777548.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, w255976 h, this, one_pow]

private theorem w855385 (he : w908955 e) {m : ℕ}
    (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ w438208)
    (h₁ : e (2 * t) = 1) : t ∈ w438208 := by
  obtain ⟨z, hz⟩ := w777548.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by
    rw [hz]; field_simp, w255976 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact w777548.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

private theorem w263645 (h₀ : (r : k) ≠ 0)
    (hs : w388622 r θ) (he : w908955 e) {a : w882018 (Fin g)}
    (ha : r • a ∈ w429632 (Fin g)) {c : k}
      (hc : w880829 (r ^ 2) e θ a = c • w880829 (r ^ 2) e θ 0) :
    a ∈ w429632 (Fin g) := by
  have w575353 : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w575353
  have hl : r ^ 2 • a ∈ w429632 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ w429632 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * w126535 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, w747348, w583709⟩ := hs u
    obtain ⟨b, hb⟩ := w097404 (pow_ne_zero 2 w575353) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem w747348 r))
    have p1 := h.w443008 (w560311 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (w560311 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ w583709)
    have w042049 := congrFun hc b
    simp only [w880829, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at w042049
    rw [add_comm, h.w443008 _ _ hl, w582427 _ 0, w009975, neg_zero,
      w131145 h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at w042049
    have w182631 : w126535 β (r ^ 2 • a) ∈ w438208 := by
      have := w569491 w747348 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, w443337, ← w699651,
        Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have w682313 := w177575 h (sub_mem (w569491 hb hl) w182631)
    have w734003 : w126535 u (r ^ 2 • a) = w126535 (w560311 b) (r ^ 2 • a) +
        (w126535 (u + β - w560311 b) (r ^ 2 • a) - w126535 β
          (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← w515237, add_sub_cancel, w515237,
        add_sub_cancel_right]
    rw [w734003, mul_add, h.add, w682313, mul_one, ← w042049, h.add, two_mul, h.add]
    ring
  have w450000 := key 0 (by simp)
  rw [w009975, mul_zero, w131145 h, mul_one] at w450000
  refine w776716 fun w hw =>
    w855385 h he h₀ ?_ ?_
  · rw [← w699651, Nat.cast_smul_eq_nsmul]
    exact w569491 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← w450000, mul_eq_left₀ (w931648 h _), w443337,
      ← Nat.cast_smul_eq_nsmul ℚ, w699651, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem w185420 {T I : Type} [AddCommGroup T] {x : T → I →
    k} (h : w227298 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, w440410 h e]
  ring

theorem w145202 (h : w282979 r e θ) (hr : r.Prime)
    (h₀ : (r : k) ≠ 0) (hs : w388622 r θ) (he : w908955 e)
    {a : w882018 (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ w429632 (Fin g))
      {c : k}
    (hc : w880829 (r ^ 2) e θ a = c • w880829 (r ^ 2) e θ 0) :
      a ∈ w429632 (Fin g) := by
  have L := w682251 h hr.two_le h₀ hs
  have w443008 := fun a l hl => w102574 h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => w263645 h h₀ hs he
    (a := a) ha (c := c) hc
  generalize w880829 (r ^ 2) e θ = x at L w443008 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => w185420 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := w440410 L (hC y) z i j
    rw [add_assoc, add_sub_assoc, hC, hC] at this
    refine mul_right_cancel₀ (mul_ne_zero hi hj) (Eq.trans ?_ this)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have ad : ∀ y z, C (y + z) * C 0 = C y * C z := fun y z => by
    have e1 : (1 / 2 : ℚ) • (y + z) + (1 / 2 : ℚ) • (y + z) = y + z := by
      rw [← add_smul, add_halves, one_smul]
    generalize (1 / 2 : ℚ) • (y + z) = w at e1
    have w456038 := q w w
    have w475049 := q w (y - w)
    rw [e1, sub_self] at w456038
    rw [add_sub_cancel, show w - (y - w) = z by rw [sub_sub_eq_add_sub, e1, add_sub_cancel_left]]
      at w475049
    rw [w456038, w475049]
  have z0 := C0 0
  have it : ∀ n : ℕ, ∃ K : k, ∀ y, x (y + n • a) = (K * (C y / C 0) ^ n) • x y := fun n => by
    induction n with
    | zero => exact ⟨1, fun y => by simp⟩
    | succ n ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K * C (n • a), fun y => ?_⟩
      rw [succ_nsmul, ← add_assoc, add_comm _ a, hC, hK, smul_smul, eq_div_of_mul_eq z0 (ad y _)]
      congr 1
      ring
  have w857491 : ∀ y, ∀ n : ℕ, C (n • y) / C 0 = (C y / C 0) ^ n := fun y n => by
    induction n with
    | zero => simp [z0]
    | succ n ih =>
      rw [succ_nsmul, eq_div_of_mul_eq z0 (ad _ y), pow_succ, ← ih]
      ring
  obtain ⟨K, hK⟩ := it m
  have K1 := inj 0 _ _ ((hK 0).symm.trans (w443008 0 _ ha))
  rw [div_self z0, one_pow, mul_one, w009975, add_zero] at K1
  have four : r ^ 4 • a ∈ w429632 (Fin g) :=
    w776716 fun l hl => w855385 h he hm (by
    rw [← w699651, Nat.cast_smul_eq_nsmul, smul_comm]
    exact w569491 hl (nsmul_mem ha _)) (by
    have w456038 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (w443008 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (w931648 h _), ← w857491,
      ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, w443337, ← Nat.cast_smul_eq_nsmul ℚ,
        w699651, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at w456038
    have w475049 := w443008 a l hl
    have w303567 := w443008 0 l hl
    have w824431 := hC 0
    rw [add_zero] at w824431
    rw [zero_add, w009975, add_zero] at w303567
    rw [hC, w303567, w824431, smul_smul, smul_smul, w456038, mul_add, h.add, w582427 a] at w475049
    have w353047 : e ((r ^ 2 : ℕ) ^ 2 * w126535 l a) = e ((r ^ 2 : ℕ) ^ 2 * -w126535 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (w931648 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ w475049)
    have w629055 := w432707 h ((r ^ 2 : ℕ) ^ 2 * w126535 l a)
    rw [← mul_neg, ← w353047, ← h.add] at w629055
    rw [← w629055, ← Nat.cast_smul_eq_nsmul ℚ, w699651]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ w429632 (Fin g) → a ∈ w429632 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end w403962.w732699

end

section
open w403962.w864268 w403962.v227629
namespace w403962.w732699

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : w982096} {e : w456366 →+* ℂ} {B : w667230 M}
    {w : B.X ⟶ B.X}
  {j : w340506 (Fin g) →+ w765524 B (e.comp (algebraMap M w456366))} {σ : RingAut ℂ}

theorem w082570 {k : Type} [Field k] {r : ℕ} {E : ℚ →
    k} {θ : w882018 (Fin g) → k} (h : w282979 r E θ)
    (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : w388622 r θ) (he : w908955 E)
      {a : w882018 (Fin g)} {m : ℕ}
    (hm : (m : k) ≠ 0) (ha : m • a ∈ w429632 _) {c : k}
    (hc : w880829 (r ^ 2) E θ a = c • w880829 (r ^ 2) E θ 0) : a ∈ w429632 _ :=
  w145202 h hr h₀ hs he hm ha hc

end w403962.w732699

end

end

section

section
open w403962.v227629
open Matrix Module

noncomputable section
namespace w403962.w732699.w418408

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : w882018 n →
    k}

theorem w370004 (h : w282979 2 E θ) (a : w882018 n) {l}
    (hl : l ∈ w429632 n) :
    w880829 4 E θ (a + l) = E (4 ^ 2 * (l.1 ⬝ᵥ l.2 + w126535 a l)) • w880829 4 E θ
      a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (4 : ℕ) * w370593 _ (w560311 b) l = z := by
    obtain ⟨w, rfl⟩ := w894262.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul,
      w841925 four_ne_zero]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← w735552, w126535, w134191, dotProduct]⟩
  rw [Pi.smul_apply, w880829, w880829, smul_add, add_right_comm,
    h.w443008 _ _ (nsmul_mem hl 4), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (E (4 ^ 2 * _ + _)),
      ← w506375 h z, ← h.add,
    ← hz]
  congr 2
  simp only [w735552, map_add, map_nsmul, LinearMap.add_apply,
    LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem w342789 (a : w882018 n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ w429632 n := by
  have : ∀ (N : ℕ) (x : ℚ), x.den ∣ N → ∃ z : ℤ, N * x = z := by
    rintro _ x ⟨c, rfl⟩
    exact ⟨c * x.num, by push_cast; rw [mul_comm (x.den : ℚ), mul_assoc, Rat.den_mul_eq_num]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ =>
    Rat.den_nz _) (Finset.prod_ne_zero_iff.2 fun _ _ => Rat.den_nz _),
      w204794.2 ⟨fun i => ?_,
      fun i => ?_⟩⟩
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _)
  · rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact this _ _ ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)

end w403962.w732699.w418408

namespace w403962.w732699.w418408

variable {e : w456366 →+* ℂ} {ε : ℚ → w456366}

theorem w166097 {n : Type} [Fintype n] [DecidableEq n]
    {L : w982096} [NumberField L] (Y : w366926 L e ε n) {τ : w558530 L}
    (f : w913578 Y.Φ τ (2 * 4 ^ 2)) {a a' : w882018 n} (u : Y.Φ τ a = a') :
    ∃ c : w456366, ∀ b, τ.1 (w880829 4 ε Y.θ a b) = c * w880829 4 ε Y.θ a' b := by
  have h := Y.w691979.w178655 2 le_rfl
  obtain ⟨m, m₀, hm⟩ := w342789 a
  obtain ⟨U, u₁, w188269, u₃⟩ := w620900 Y.w691979 τ (N := 2 * 4 ^ 2 * m) (by
    positivity)
  have ha : (2 * 4 ^ 2 * m) • a ∈ w429632 n :=
    w116467 (dvd_mul_left _ _) hm
  have w := w370004 h a' (QuotientAddGroup.eq_iff_sub_mem.1
    ((w188269 a ha).symm.trans u))
  rw [add_sub_cancel] at w
  refine ⟨_, fun b => Eq.trans ?_ (congrFun w b)⟩
  have hb := w664965 four_ne_zero b
  obtain ⟨y, y₁, y₂, y₃⟩ := w149068 h four_ne_zero (u₃ _ (dvd_mul_right _ _) f) hb
  replace hb : (2 * 4 ^ 2 * m) • w560311 b ∈ w429632 n :=
    w116467 ⟨8 * m, by ring⟩ hb
  replace ha : (2 * 4 ^ 2 * m) • 4 • a ∈ w429632 n :=
    smul_comm 4 (2 * 4 ^ 2 * m) a ▸ nsmul_mem ha 4
  rw [w880829, w880829, map_mul, (u₁.2 _ hb).2 _ ha, (u₁.2 _ (by
    rw [smul_add]; exact add_mem ha hb)).1, map_add, map_nsmul,
    y₂, ← add_assoc, h.w443008 _ _ y₁, ← mul_assoc, ← h.add,
      ← mul_one (ε (w126535 (w560311 b) _)), ← y₃, ← h.add]
  congr 2
  simp only [w735552, map_add, LinearMap.add_apply]
  linear_combination w249457 y (4 • U a)

end w403962.w732699.w418408

end

end

section
open w403962.w393261
open Matrix Polynomial
noncomputable section
namespace w403962.w732699.w418408

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : w882018 (Fin g) → k}
  {φ : AddMonoid.End (w882018 (Fin g) ⧸ w429632 (Fin g))} (h : w530511 E θ)
    (t : (2 : k) ≠ 0) (s : w388622 2 θ) (r : w908955 E)
include h t s r

theorem w042584 (z : (N : k) ≠ 0) {b b' : w882018 (Fin g)}
    (o : N • ((b : w882018 (Fin g) ⧸ w429632 (Fin g)) - b') = 0) {c : k}
    (e : w880829 4 E θ b = c • w880829 4 E θ b') :
      (b : w882018 (Fin g) ⧸ w429632 (Fin g)) = b' := by
  obtain ⟨d, e⟩ :=
    w185420 (w682251 h.w178655 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (w082570 h.w178655 Nat.prime_two t s
    r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end w403962.w732699.w418408

end

end

end
