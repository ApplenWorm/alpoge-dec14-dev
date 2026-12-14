import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M89706
import P.M54870
import P.M83603

namespace w239205.T.w412147

open Matrix MvPolynomial w242173.K w123946
variable {g : ℕ} {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : w811617 (Fin g) → k}

open w136695 in
theorem w577316 (h : w702885 r e θ) {m : ℕ} (m0 : m ≠ 0) (a : w811617 (Fin g)) {l} (hl : l ∈ w829584 (Fin g)) :
    w972854 m e θ (a + l) = e (m ^ 2 * (l.1 ⬝ᵥ l.2 + w419095 a l)) • w972854 m e θ a := by
  funext b
  obtain ⟨z, hz⟩ : ∃ z : ℤ, m * w041028 _ (w837989 b) l = z := by
    obtain ⟨w, rfl⟩ := w230604.1 hl
    rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul, w819346 m0]
    exact ⟨(fun i => (b.1 i : ℤ)) ⬝ᵥ w.2 - (fun i => (b.2 i : ℤ)) ⬝ᵥ w.1, by
      simp [← w584172, w419095, w662402, dotProduct]⟩
  rw [Pi.smul_apply, w972854, w972854, smul_add, add_right_comm, h.w443008 _ _ (nsmul_mem hl m), smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← h.add, ← h.add, ← mul_one (e (m ^ 2 * _ + _)), ← w289849 h z, ← h.add,
    ← hz]
  congr 2
  simp only [w584172, map_add, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst,
    Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  ring

theorem w803319 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : w462184 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) (i j : I) :
    x (a + b) i * x (a - b) j = c ^ 2 * (x (a' + b) i * x (a' - b) j) := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (h.ne b)
  obtain ⟨P, h1, h2⟩ := h.law i j fun _ => l
  have := h2 a b
  rw [e, w938907.v563462 h1, h2, ← mul_assoc] at this
  exact (mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hl) this).symm

abbrev w539048 : AddSubgroup ℚ := AddSubgroup.zmultiples 1

theorem w724996 {t : ℚ} : t ∈ w539048 ↔ ∃ z : ℤ, (z : ℚ) = t := by
  simp [AddSubgroup.mem_zmultiples_iff]

theorem w230604 {a : w811617 (Fin g)} : a ∈ w829584 (Fin g) ↔ (∀ i, a.1 i ∈ w539048) ∧ ∀ i, a.2 i ∈ w539048 := by
  simp only [w829584, AddSubgroup.mem_prod, AddSubgroup.mem_pi, Set.mem_univ, forall_const]

theorem w361309 {u v : Fin g → ℚ} (hu : ∀ i, u i ∈ w539048) (w573381 : ∀ i, v i ∈ w539048) : u ⬝ᵥ v ∈ w539048 :=
  sum_mem fun i _ => by
    obtain ⟨x, hx⟩ := w724996.1 (hu i)
    obtain ⟨y, hy⟩ := w724996.1 (w573381 i)
    exact w724996.2 ⟨x * y, by rw [Int.cast_mul, hx, hy]⟩

theorem w622947 {a b : w811617 (Fin g)} (ha : a ∈ w829584 (Fin g)) (hb : b ∈ w829584 (Fin g)) : w419095 a b ∈ w539048 :=
  sub_mem (w361309 (w230604.1 ha).1 (w230604.1 hb).2) (w361309 (w230604.1 ha).2 (w230604.1 hb).1)

theorem w725612 {a : w811617 (Fin g)} (h : ∀ w ∈ w829584 (Fin g), w419095 w a ∈ w539048) : a ∈ w829584 (Fin g) := by
  have s : ∀ i j : Fin g, (Pi.single i 1 : Fin g → ℚ) j ∈ w539048 := fun i j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [AddSubgroup.mem_zmultiples 1, zero_mem _]
  refine w230604.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [w419095] using h (0, Pi.single i 1) (w230604.2 ⟨fun _ => zero_mem _, s i⟩)
  · simpa [w419095] using h (Pi.single i 1, 0) (w230604.2 ⟨s i, fun _ => zero_mem _⟩)

theorem w182256 (t : ℚ) (a b : w811617 (Fin g)) : w419095 (t • a) b = t * w419095 a b := by
  simp [w419095, mul_sub]

theorem w155297 (t : ℚ) (a b : w811617 (Fin g)) : w419095 a (t • b) = t * w419095 a b := by
  simp [w419095, mul_sub]

theorem w428583 (a a' b : w811617 (Fin g)) : w419095 (a + a') b = w419095 a b + w419095 a' b := by
  simp only [w419095, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

theorem w557802 (a b : w811617 (Fin g)) : w419095 a b = -w419095 b a := by
  simp only [w419095, dotProduct_comm a.1, dotProduct_comm a.2]
  ring

theorem w309012 (b : w811617 (Fin g)) : w419095 0 b = 0 := by simp [w419095]

theorem w924620 {M : ℕ} (hM : M ≠ 0) {u : w811617 (Fin g)} (hu : M • u ∈ w829584 (Fin g)) :
    ∃ b : w529675 (Fin g) M, u - w837989 b ∈ w829584 (Fin g) := by
  have key : ∀ t : ℚ, M • t ∈ w539048 → ∃ j : Fin M, t - (j : ℚ) / M ∈ w539048 := fun t ht => by
    obtain ⟨z, hz⟩ := w724996.1 ht
    have M0 : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
    have h1 := Int.emod_nonneg z M0.ne'
    have h2 := Int.emod_lt_of_pos z M0
    refine ⟨⟨(z % M).toNat, by omega⟩, w724996.2 ⟨z / M, ?_⟩⟩
    have h3 : (((z % M).toNat : ℕ) : ℚ) = ((z % M : ℤ) : ℚ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((M * (z / M) + z % M : ℤ) : ℚ) = z := by rw [Int.mul_ediv_add_emod]
    have h5 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [nsmul_eq_mul] at hz
    push_cast at h4
    simp only [h3]
    field_simp
    linear_combination h4 + hz
  choose b₁ h₁ using fun i => key (u.1 i) ((w230604.1 hu).1 i)
  choose b₂ h₂ using fun i => key (u.2 i) ((w230604.1 hu).2 i)
  exact ⟨(b₁, b₂), w230604.2 ⟨h₁, h₂⟩⟩

section
variable (h : w702885 r e θ)
include h

theorem w265309 : e 0 = 1 := by
  have := h.add 1 0
  rw [add_zero, h.one] at this
  linear_combination this

theorem w836338 (t : ℚ) : e t * e (-t) = 1 := by rw [← h.add, add_neg_cancel, w265309 h]

theorem w506093 (t : ℚ) : e t ≠ 0 := left_ne_zero_of_mul_eq_one (w836338 h t)

theorem w033234 (n : ℕ) (t : ℚ) : e (n * t) = e t ^ n := by
  induction n with
  | zero => simp [w265309 h]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h.add, ih, pow_succ]

theorem w210019 (z : ℤ) (t : ℚ) : e (z * t) = 1 ↔ e t ^ z.natAbs = 1 := by
  rw [← w033234 h]
  rcases Int.natAbs_eq z with c | c
  · rw [← Int.cast_natCast, ← c]
  · have := w836338 h (z.natAbs * t)
    rw [← neg_mul, ← Int.cast_natCast, ← Int.cast_neg, ← c, Int.cast_natCast] at this
    exact ⟨fun a => by rwa [a, mul_one] at this, fun a => by rwa [a, one_mul] at this⟩

theorem w289849 {t : ℚ} (ht : t ∈ w539048) : e (2 * t) = 1 := by
  obtain ⟨z, rfl⟩ := w724996.1 ht
  have : e 2 = 1 := by rw [← one_add_one_eq_two, h.add, h.one]; ring
  rw [mul_comm, w210019 h, this, one_pow]

theorem w110703 (he : w841992 e) {m : ℕ} (hm : (m : k) ≠ 0) {t : ℚ} (ht : m * t ∈ w539048)
    (h₁ : e (2 * t) = 1) : t ∈ w539048 := by
  obtain ⟨z, hz⟩ := w724996.1 ht
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  rw [show 2 * t = z * (2 / m) by rw [hz]; field_simp, w210019 h] at h₁
  obtain ⟨y, rfl⟩ := Int.natCast_dvd.2 ((he m hm).dvd_of_pow_eq_one _ h₁)
  exact w724996.2 ⟨y, mul_left_cancel₀ m0 (by exact_mod_cast hz)⟩

theorem v791119 (h₀ : (r : k) ≠ 0) (hs : w359708 r θ) (he : w841992 e) {a : w811617 (Fin g)}
    (ha : r • a ∈ w829584 (Fin g)) {c : k} (hc : w972854 (r ^ 2) e θ a = c • w972854 (r ^ 2) e θ 0) :
    a ∈ w829584 (Fin g) := by
  have w575353 : r ≠ 0 := by rintro rfl; exact h₀ Nat.cast_zero
  have r1 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w575353
  have hl : r ^ 2 • a ∈ w829584 (Fin g) := by rw [_root_.sq, mul_smul]; exact nsmul_mem ha r
  have key : ∀ u, r ^ 2 • u ∈ w829584 (Fin g) →
      e ((r ^ 2 • a).1 ⬝ᵥ (r ^ 2 • a).2) * e (2 * w419095 u (r ^ 2 • a)) = c := fun u hu => by
    obtain ⟨β, w747348, w583709⟩ := hs u
    obtain ⟨b, hb⟩ := w924620 (pow_ne_zero 2 w575353) (u := u + β) (by
      rw [smul_add]
      exact add_mem hu (by rw [_root_.sq, mul_smul]; exact nsmul_mem w747348 r))
    have p1 := h.w443008 (w837989 b) _ hb
    rw [add_sub_cancel] at p1
    have p2 : θ (w837989 b) ≠ 0 := right_ne_zero_of_mul (p1 ▸ w583709)
    have w042049 := congrFun hc b
    simp only [w972854, Pi.smul_apply, smul_zero, zero_add, smul_eq_mul] at w042049
    rw [add_comm, h.w443008 _ _ hl, w557802 _ 0, w309012, neg_zero, w265309 h, one_mul, ← mul_assoc,
      mul_left_inj' p2] at w042049
    have w182631 : w419095 β (r ^ 2 • a) ∈ w539048 := by
      have := w622947 w747348 ha
      rw [← Nat.cast_smul_eq_nsmul ℚ r β, w182256, ← w155297, Nat.cast_smul_eq_nsmul,
        ← mul_smul, ← _root_.sq] at this
      exact this
    have w682313 := w289849 h (sub_mem (w622947 hb hl) w182631)
    have w734003 : w419095 u (r ^ 2 • a) = w419095 (w837989 b) (r ^ 2 • a) +
        (w419095 (u + β - w837989 b) (r ^ 2 • a) - w419095 β (r ^ 2 • a)) := by
      rw [← add_sub_assoc, ← w428583, add_sub_cancel, w428583, add_sub_cancel_right]
    rw [w734003, mul_add, h.add, w682313, mul_one, ← w042049, h.add, two_mul, h.add]
    ring
  have w450000 := key 0 (by simp)
  rw [w309012, mul_zero, w265309 h, mul_one] at w450000
  refine w725612 fun w hw => w110703 h he h₀ ?_ ?_
  · rw [← w155297, Nat.cast_smul_eq_nsmul]
    exact w622947 hw ha
  · have := key (((r : ℚ) ^ 2)⁻¹ • w) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 2 r1),
        one_smul])
    rw [← w450000, mul_eq_left₀ (w506093 h _), w182256, ← Nat.cast_smul_eq_nsmul ℚ, w155297, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_ne_zero 2 r1)] at this
    exact this

end

theorem w804858 {T I : Type} [AddCommGroup T] {x : T → I → k} (h : w462184 r x)
    {a a' : T} {c : k} (e : x a = c • x a') (b : T) : ∃ d : k, x (a + b) = d • x (a' + b) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne (a - b))
  refine ⟨c ^ 2 * x (a' - b) j / x (a - b) j, funext fun i => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj, w803319 h e]
  ring

theorem inj (h : w702885 r e θ) (hr : r.Prime) (h₀ : (r : k) ≠ 0) (hs : w359708 r θ) (he : w841992 e)
    {a : w811617 (Fin g)} {m : ℕ} (hm : (m : k) ≠ 0) (ha : m • a ∈ w829584 (Fin g)) {c : k}
    (hc : w972854 (r ^ 2) e θ a = c • w972854 (r ^ 2) e θ 0) : a ∈ w829584 (Fin g) := by
  have L := w389528 h hr.two_le h₀ hs
  have w443008 := fun a l hl => w577316 h (pow_ne_zero 2 hr.ne_zero) a (l := l) hl
  have st := fun a ha c hc => v791119 h h₀ hs he (a := a) ha (c := c) hc
  generalize w972854 (r ^ 2) e θ = x at L w443008 st hc
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by rintro rfl; exact hm Nat.cast_zero)
  have inj : ∀ y, ∀ s s' : k, s • x y = s' • x y → s = s' := fun y s s' e =>
    smul_left_injective k (L.ne y) e
  choose C hC using fun y => w804858 L hc y
  simp only [zero_add] at hC
  have C0 : ∀ y, C y ≠ 0 := fun y e => L.ne _ (by rw [hC y, e, zero_smul])
  have q : ∀ y z, C (y + z) * C (y - z) = C y ^ 2 := fun y z => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne (y + z))
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (L.ne (y - z))
    have := w803319 L (hC y) z i j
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
  rw [div_self z0, one_pow, mul_one, w309012, add_zero] at K1
  have four : r ^ 4 • a ∈ w829584 (Fin g) := w725612 fun l hl => w110703 h he hm (by
    rw [← w155297, Nat.cast_smul_eq_nsmul, smul_comm]
    exact w622947 hl (nsmul_mem ha _)) (by
    have w456038 := inj _ _ _ ((hK ((m : ℚ)⁻¹ • l)).symm.trans (w443008 _ _ ha))
    rw [K1, mul_add, h.add, mul_right_inj' (w506093 h _), ← w857491, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_inv_smul₀ m0, w182256, ← Nat.cast_smul_eq_nsmul ℚ, w155297, inv_mul_cancel_left₀ m0,
      div_eq_iff z0] at w456038
    have w475049 := w443008 a l hl
    have w303567 := w443008 0 l hl
    have w824431 := hC 0
    rw [add_zero] at w824431
    rw [zero_add, w309012, add_zero] at w303567
    rw [hC, w303567, w824431, smul_smul, smul_smul, w456038, mul_add, h.add, w557802 a] at w475049
    have w353047 : e ((r ^ 2 : ℕ) ^ 2 * w419095 l a) = e ((r ^ 2 : ℕ) ^ 2 * -w419095 l a) :=
      mul_left_cancel₀ (mul_ne_zero z0 (w506093 h ((r ^ 2 : ℕ) ^ 2 * l.1 ⬝ᵥ l.2)))
        (by linear_combination inj 0 _ _ w475049)
    have w629055 := w836338 h ((r ^ 2 : ℕ) ^ 2 * w419095 l a)
    rw [← mul_neg, ← w353047, ← h.add] at w629055
    rw [← w629055, ← Nat.cast_smul_eq_nsmul ℚ, w155297]
    congr 1
    push_cast
    ring)
  have down : ∀ j, r ^ j • a ∈ w829584 (Fin g) → a ∈ w829584 (Fin g) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro e
      obtain ⟨K, hK⟩ := it (r ^ j)
      exact ih (st _ (by rwa [pow_succ', mul_smul] at e) _ (by simpa using hK 0))
  exact down 4 four

end w239205.T.w412147
