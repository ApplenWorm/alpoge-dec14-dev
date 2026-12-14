import P.M42444
import P.M45329
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

variable {w w' : w189449 l}
variable (H Λ) in
def w957791 (w : w189449 l) : Prop := ∃ ω ∈ w104045 H Λ, ∀ v, w v = ω v
theorem w957791.v122109 : w957791 H Λ (.refl _) := ⟨1, one_mem _, fun _ => rfl⟩
theorem w957791.mul (h : w957791 H Λ w) (h' : w957791 H Λ w') : w957791 H Λ (w'.trans w) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem a c, fun v => by rw [AddEquiv.trans_apply, b, d]; rfl⟩
theorem w957791.v308409 (h : w957791 H Λ w) : w957791 H Λ w.symm :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := w685937 a
  ⟨ω, c, fun v => w.symm_apply_eq.2 (by rw [b]; exact (LinearMap.congr_fun d v).symm)⟩
variable (H Λ A) in
def w247045 : Set (w427199 n R) := {g | g ∈ G H Λ A ∧ ∃ w, v174850 H w g ∧ w957791 H Λ w}
theorem w247045.mul (h : g ∈ w247045 H Λ A) (h' : g' ∈ w247045 H Λ A) : g * g' ∈ w247045 H Λ A :=
  let ⟨a, _, b, b'⟩ := h; let ⟨c, _, d, d'⟩ := h'; ⟨mul_mem a c, _, b.mul d, b'.mul d'⟩
theorem w247045.tor (h : g ∈ T H A) : g ∈ w247045 H Λ A := ⟨w202949 h, _, w115973 h, .v122109⟩
theorem w247045.v308409 (γ : w161820 H R) (h : g ∈ w247045 H Λ A) : ∃ g' ∈ w247045 H Λ A, g * g' = 1 :=
  let ⟨a, _, b, b'⟩ := h; let ⟨g', c, d⟩ := w086024 γ a; ⟨g', ⟨c, _, b.v308409 d, b'.v308409⟩, d⟩
theorem w247045.N [Nontrivial R] (γ : w161820 H R) (h : g ∈ w247045 H Λ A) : g ∈ N H Λ A :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.v345744 hj e⟩⟩
theorem w755921 (γ : w161820 H R) (hm : IsUnit (m : R)) : ∃ p : R, 2 * p = m ∧ IsUnit p :=
  ⟨Ring.inverse 2 * m, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul hm⟩
theorem w112899.w469213 (γ : w112899 H R) (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ p : R, IsUnit p ∧ ∀ a ∈ A, ∀ b ∈ A,
    p * b * a = -1 → ∃ s ∈ w247045 H Λ A, x H i a = x H j (-b) * s * x H j (-b) := by
  have hj := w885192 e hi
  obtain ⟨m, ν, c, hm⟩ := γ.w255345 j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := w755921 γ.tow161820 hm
  refine ⟨p, up, fun a ha b hb f => ⟨_, ⟨mul_mem (mul_mem (w808477 hj (w532924 e h) hb) (w808477 hi h ha)) (w808477 hj (w532924 e h) hb), _,
    w349312 γ.tow161820 c hp f, _, w452039 c (w532924 e h), fun _ => rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, w528672 γ.tow161820 hj, mul_one, ← mul_assoc, mul_eq_one_comm.1 (w528672 γ.tow161820 hj b), one_mul]
theorem v174850.pass [Nontrivial R] (γ : w161820 H R) (hg : g ∈ G H Λ A) (h : v174850 H w g) (hi : H.wt i ≠ 0) (k : H.wt i ∈ Λ) :
    ∃ i' c, H.wt i' = w.symm (H.wt i) ∧ H.wt i' ≠ 0 ∧ H.wt i' ∈ Λ ∧ ∀ a, x H i a * g = g * x H i' (c * a) := by
  obtain ⟨g', g1, e⟩ := w086024 γ hg
  obtain ⟨i', e1, e2⟩ := (h.v308409 e).ex γ g1 i
  refine ⟨i', g' i' i, e1, e1 ▸ (map_ne_zero_iff _ w.symm.injective).2 hi, by simpa using add_mem e2 k, fun a => ?_⟩
  rw [← one_mul (x H i a), ← e, mul_assoc g, (h.v308409 e).conj (w165530 γ g1) hi e1, mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]
theorem w696268 (γ : w161820 H R) (h : g ∈ w938593 H Λ ⊤ ν) (v) : w071842 H R v * g * w071842 H R v = w071842 H R v := Matrix.ext fun a b => by
  rw [w071842, mul_diagonal, diagonal_mul, diagonal_apply]
  by_cases f : H.wt a = H.wt b
  · rw [sub_eq_zero.1 (show g a b - (1 : w427199 n R) a b = 0 from ((w340474 γ).1 h).2 a b fun z => w123341 z (sub_eq_zero.2 f)), one_apply, ← f]
    split_ifs <;> simp
  · rw [if_neg fun z : a = b => f (by rw [z])]
    split_ifs with p q
    exacts [(f (p.trans q.symm)).elim, mul_zero _, by simp, by simp]
theorem w551607 (v) : w071842 H R v * w071842 H R v = w071842 H R v := by
  rw [w071842, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem w145165 {P Q u u' : w427199 n R} (h1 : g * Q = P * g * Q) (h2 : P * g' = g' * Q) (h3 : P * u * P = P) (h4 : Q * u' * Q = Q)
    (e : u * g = g' * u') : g * Q = g' * Q :=
  calc g * Q = P * u * P * g * Q := by rw [h3, ← h1]
    _ = P * u * (P * g * Q) := by simp only [mul_assoc]
    _ = P * (u * g) * Q := by rw [← h1]; simp only [mul_assoc]
    _ = g' * (Q * u' * Q) := by rw [e, ← mul_assoc, h2]; simp only [mul_assoc]
    _ = g' * Q := by rw [h4]
theorem w112899.v062926 (γ : w112899 H R) (h : w954675 H.L g) (e : g * w071842 H R 0 = w071842 H R 0) : g ∈ w681938 H R {0} := fun a b f => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (show H.wt a - H.wt b ≠ 0 from f)
  obtain ⟨z, hz⟩ := γ.tow161820.v668078 (w390409 (Pi.single k 1))
  have z0 : w071842 H R 0 *ᵥ z = z := funext fun s => by
    rw [w071842, mulVec_diagonal]
    split_ifs with p
    exacts [one_mul _, by rw [γ.tow161820.v928440 (S := {0}) (y := z) (hz ▸ w512823 _) p, mul_zero]]
  have w617143 : g *ᵥ z = z := by rw [← z0, mulVec_mulVec, e]
  have := h z
  rw [w617143, ← hz] at this
  have := w536605 this a b
  rw [v201174, mul_diagonal, diagonal_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact (γ.sep a b k hk).mul_right_eq_zero.1 (by push_cast; linear_combination -this)
theorem v174850.w133764 (h : v174850 H w g) (v) : g * w071842 H R v = w071842 H R (w v) * g * w071842 H R v := by rw [h.v424999, mul_assoc, w551607]
theorem w112899.w118672 (γ : w112899 H R) (hm : w954675 H.L g) (h0 : g * w071842 H R 0 = w071842 H R 0 * g * w071842 H R 0) (hg : g' ∈ G H Λ A) (h : v174850 H w g')
    {u u'} (hu : u ∈ w938593 H Λ ⊤ μ) (hu' : u' ∈ w938593 H Λ ⊤ ν) (e : u * g = g' * u') : g = g' := by
  obtain ⟨s, s1, s2⟩ := w086024 γ.tow161820 hg
  have h1 := w145165 h0 (by simpa only [map_zero] using h.v424999 0) (w696268 γ.tow161820 hu 0) (w696268 γ.tow161820 hu' 0) e
  have h2 := h.mul (w153420 (γ.v062926 ((w165530 γ.tow161820 s1).mul hm) (by rw [mul_assoc, h1, ← mul_assoc, mul_eq_one_comm.1 s2, one_mul])))
  rw [← mul_assoc, s2, one_mul] at h2
  ext a b
  simpa [w071842] using w536605 (w145165 (h2.w133764 (H.wt b)) (h.v424999 _) (w696268 γ.tow161820 hu _) (w696268 γ.tow161820 hu' _) e) a b
theorem w095330 : w581521.w825663 H.L R * w071842 H R 0 = w071842 H R 0 * w581521.w825663 H.L R := Matrix.ext fun a b => by
  rw [w071842, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a + H.wt b = 0
  · simp [eq_neg_of_add_eq_zero_right f]
  · have : (H.L.c a * H.L.c b).trace = 0 := Finset.sum_eq_zero fun s _ => (Matrix.mul_apply (M := H.L.c a) (N := H.L.c b)).trans <|
      Finset.sum_eq_zero fun t _ => by_contra fun z => f (by
      have h1 := H.w779923 _ _ _ (left_ne_zero_of_mul z)
      rw [H.w779923 _ _ _ (right_ne_zero_of_mul z), ← add_assoc] at h1
      simpa using h1)
    simp [w581521.w825663, this]
theorem w301539 (hi : H.wt i = 0) : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
  rw [w689330]; ext a b
  by_cases f : a = b
  · simp [f]
  · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (w866594 hi z).1]
theorem w551501 [IsDomain R] (γ : w161820 H R) (h : g ∈ N H Λ A) (e : g * g' = 1) : g' * w071842 H R 0 = w071842 H R 0 * g' * w071842 H R 0 := by
  have hm := w165530 γ h.1
  have h0 : ∀ a j, H.wt a = 0 → H.wt j ≠ 0 → g a j = 0 := fun a j f hj => by_contra fun z => by
    obtain ⟨i, hi⟩ := h.2 j hj
    obtain rfl : a = i := by_contra fun y => z (hi a y)
    have c1 := hm.w819044 e (Pi.single j 1)
    have c2 : ∀ M, g' * (g * M) = M := fun M => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
    have w915672 : (g * ad H.L R (Pi.single j 1) * g') ^ 3 = g * ad H.L R (Pi.single j 1) ^ 3 * g' := by simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2]
    rw [← c1, γ.w778835 j hj, mul_zero, zero_mul, v345744 hi, w758509, w301539 f, smul_pow, diagonal_pow] at w915672
    have w905775 := γ.inj (y := Pi.single a 1) (by
      rw [w301539 f, ← diagonal_zero]; congr 1; funext s
      simpa [z] using w536605 w915672 s s)
    simpa using congrFun w905775 a
  have h1 : gᵀ * w071842 H R 0 = w071842 H R 0 * gᵀ * w071842 H R 0 := Matrix.ext fun a b => by
    rw [w071842, mul_diagonal, mul_diagonal, diagonal_mul, transpose_apply]
    by_cases p : H.wt a = 0 <;> by_cases q : H.wt b = 0 <;> simp [p, q, h0]
  have h2 : w581521.w825663 H.L R * g' = gᵀ * w581521.w825663 H.L R := by
    conv_lhs => rw [← hm.w825663 e]
    rw [mul_assoc, e, mul_one]
  refine ((isUnit_iff_isUnit_det _).2 γ.w825663).mul_left_cancel ?_
  rw [← mul_assoc, h2, mul_assoc, w095330, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, w095330, mul_assoc _ _ g', h2]
  simp only [mul_assoc, w095330]

theorem w112899.w513709 [Nontrivial R] (γ : w112899 H R) (hμ : w682062 H Λ μ) (hν : w682062 H Λ ν) {J : Set (w427199 n R)} (h1 : 1 ∈ J)
    (w513829 : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν ∨ ¬IsUnit a → ∀ y ∈ J, x H i a * y ∈ J) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ w938593 H Λ ⊤ μ, ∃ s ∈ w247045 H Λ ⊤, ∃ y ∈ J, g = u * s * y := by
  have := v738330 γ.tow161820 γ.w739279 (Z := {z | ∃ s ∈ w247045 H Λ ⊤, ∃ y ∈ J, z = s * y}) ?_ hμ ⟨1, w247045.tor (one_mem _), 1, h1, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, w247045.mul (w247045.tor (w954821 t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi w456038 e a _ ⟨s, ⟨s1, w, s2⟩, u, hu, rfl⟩
  obtain ⟨i', c, e1, p1, p2, w042049⟩ := s2.1.pass γ.tow161820 s1 hi w456038
  obtain ⟨j', d, e2, w087246, w105579, w358612⟩ := s2.1.pass γ.tow161820 s1 (w885192 e hi) (w532924 e w456038)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν ∨ ¬IsUnit (c * a)
  · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, w513829 _ _ p1 p2 f u hu, rfl⟩, by rw [v757584, one_mul, ← mul_assoc, w042049, mul_assoc]⟩
  obtain ⟨f1, f2⟩ := not_or.1 f
  obtain ⟨p, up, r⟩ := γ.w469213 (A := ⊤) hi w456038 e
  obtain ⟨b, hb⟩ := (up.mul (isUnit_of_mul_isUnit_right (not_not.1 f2))).exists_right_inv
  obtain ⟨s', r1, r2⟩ := r a trivial (-b) trivial (by linear_combination -hb)
  refine ⟨- -b, _, ⟨_, w247045.mul r1 ⟨s1, w, s2⟩, _, w513829 j' (d * - -b) w087246 w105579 (Or.inl (by have := hν i' p1 p2; rw [w964868 e']; omega))
    u hu, rfl⟩, ?_⟩
  rw [r2, mul_assoc, ← mul_assoc (x H j _) s, w358612]
  simp only [mul_assoc]
section
variable {k : Type} [Field k] (γ : w112899 H k) {g : w427199 n k}
include γ
theorem w112899.w948444 (hμ : w682062 H Λ μ) (hν : w682062 H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ w938593 H Λ ⊤ μ, ∃ s ∈ w247045 H Λ ⊤, ∃ u' ∈ w938593 H Λ ⊤ ν, g = u * s * u' :=
  γ.w513709 hμ hν (J := {y | y ∈ w938593 H Λ (⊤ : Subring k) ν}) (one_mem (w938593 H Λ ⊤ ν)) (fun i a _ b c y hy => c.elim
    (fun c => mul_mem (w747137 (A := ⊤) b c trivial) hy) fun c => by
    rwa [not_not.1 (mt isUnit_iff_ne_zero.2 c), v757584, one_mul]) hg
theorem w112899.w049119 (h : g ∈ N H Λ ⊤) : g ∈ w247045 H Λ ⊤ := by
  obtain ⟨g', a, e⟩ := w086024 γ.tow161820 h.1
  obtain ⟨u, b, s, ⟨c, w, d, d'⟩, u', f, rfl⟩ := γ.w948444 (w546576 γ.w739279) (w546576 γ.w739279) a
  obtain ⟨v, v1, v2⟩ := w340419 γ.tow161820 b
  rw [γ.w118672 (w165530 γ.tow161820 a) (w551501 γ.tow161820 h e) c d v1 f (by rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul])] at e
  exact ⟨h.1, _, d.v308409 (mul_eq_one_comm.1 e), d'.v308409⟩
end
theorem w112899.v687809 (γ : w112899 H R) (h2 : IsUnit (2 : A)) (a : g ∈ G H Λ A) (b : g' ∈ G H Λ A) (h : v174850 H w g) (h' : v174850 H w g') :
    ∃ t ∈ T H A, g = g' * t := by
  obtain ⟨r, r1, r2⟩ := w086024 γ.tow161820 b
  obtain ⟨s, -, s2⟩ := w086024 γ.tow161820 (mul_mem r1 a)
  exact ⟨r * g, γ.tor (w165530 γ.tow161820 (mul_mem r1 a)) s2 (h.v156606 (h'.v308409 r2)) fun i => w740360 h2 (mul_mem r1 a) i i,
    by rw [← mul_assoc, r2, one_mul]⟩
theorem w112899.v302180 [Nontrivial R] (γ : w112899 H R) (h2 : IsUnit (2 : A)) : ∃ r : (Fin n → Fin n) → w427199 n R, (∀ f, r f ∈ w247045 H Λ A) ∧
    ∀ g ∈ w247045 H Λ A, ∃ f, ∃ t ∈ T H A, g = r f * t := by
  let Q : (Fin n → Fin n) → w427199 n R → Prop := fun f g => g ∈ G H Λ A ∧ ∃ w, (v174850 H w g ∧ w957791 H Λ w) ∧ ∀ j, H.wt (f j) = w (H.wt j)
  have : ∀ f, ∃ r ∈ w247045 H Λ A, (∃ g, Q f g) → Q f r := fun f => by
    by_cases h : ∃ g, Q f g
    · obtain ⟨g, a, w, b, c⟩ := h
      exact ⟨g, ⟨a, w, b⟩, fun _ => ⟨a, w, b, c⟩⟩
    · exact ⟨1, w247045.tor (one_mem _), fun z => (h z).elim⟩
  choose r r1 r2 using this
  refine ⟨r, r1, fun g ⟨a, w, b⟩ => ?_⟩
  choose f hf using b.1.ex γ.tow161820 a
  obtain ⟨w087246, w579066, w105579, w358612⟩ := r2 f ⟨g, a, w, b, fun j => (hf j).1⟩
  exact ⟨f, γ.v687809 h2 a w087246 (fun s t z => b.1 s t (by rwa [← (hf t).1, w358612])) w105579.1⟩

theorem w219002 : w879561 := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := w321958 σ
  refine ⟨c + n ^ n + 1, by omega, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.w948444 (w546576 σ) (w546576 σ) hg
    exact ⟨u, a, s, w247045.N γ.tow161820 b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.w049119 a
    obtain ⟨w747348, _, w583709, -⟩ := γ.w049119 b
    exact γ.w118672 (w165530 γ.tow161820 a1) (by simpa only [map_zero] using a2.w133764 0) w747348 w583709 p q e
  · obtain ⟨r, r1, r2⟩ := γ.v302180 (Λ := Λ) (hc _ (by omega) _ ok.v791575).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact w247045.N γ.tow161820 (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.w049119 hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩

end w581521.w476069.v011509
