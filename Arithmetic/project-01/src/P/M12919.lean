import P.M51775
import P.M88036

namespace w595962

open w242173.K w123946 Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (w811617 (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ τ : Γ} {a a' t t' : w811617 (Fin g)}

def w888744 (L : AddSubgroup (w811617 (Fin g))) (q : ℕ) (t : w811617 (Fin g)) : Prop := ∀ l ∈ L, ∃ z : ℤ, q * w419095 t l = z

def w168773 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (w811617 (Fin g))) (q : ℕ) : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | w463289 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ => mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem w463289.mul (h : w463289 Ω L q F) (h' : w463289 Ω L q' G) : w463289 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, w561525.w958366]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [v159054, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, w561525.w958366]
    ring

theorem w463289.v414582 (w976298 : w421579 Ω) (h : w463289 Ω L q F) (ht : w888744 L q t) :
    w463289 Ω L q (v159054 q (v382633 t) F) := by
  refine ⟨h.1.v159054 w976298 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [w883849, w883849, add_comm, w591926, w591926, w944183 l]
  refine congrArg (· • _) (w561525.w001669 z ?_)
  have : (q : ℂ) * (w419095 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem w416337 (w976298 : w421579 Ω) {c : ℝ} (h : w750543 Ω c F) (z : ∀ a, F (v382633 a) = 0) : F = 0 := by
  exact h.v887515.ext_on w602049 continuous_zero fun x hx => (w840024 hx).elim fun a e => e ▸ z a

theorem w554083 (w976298 : w421579 Ω) (r₀ : r ≠ 0) (t : w811617 (Fin g)) : v412643 Ω r t ≠ 0 := by
  refine fun e => w976298.w202960 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - v382633 t))
  rw [v412643, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), v159054, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (w384488 _)

theorem w040034 {c : ℝ} (h : w750543 Ω c F) (s : ℝ) : w750543 Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : w040329 (s • v) = (s : ℂ) • w040329 v := funext fun i => by simp [w040329]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : w443008 Ω (s • x) = (s : ℂ) • w443008 Ω x := by simp only [w443008, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem w717194 (c s : ℝ) (b : V (Fin g)) (F : V (Fin g) → ℂ) :
    (v159054 (s ^ 2 * c) b fun x => F (s • x)) = fun x => v159054 c (s • b) F (s • x) := by
  funext x
  rw [v159054, v159054, smul_add, w561525.w370283, w561525.w542873]
  congr 2
  push_cast
  ring

theorem w886775 (a : w811617 (Fin g)) (G : V (Fin g) → ℂ) :
    (v159054 (r ^ 2 : ℕ) (v382633 a) fun x => G ((r : ℝ) • x)) = fun x => v159054 1 (v382633 (r • a)) G ((r : ℝ) • x) := by
  rw [w882731, ← w717194, mul_one, Nat.cast_pow]

theorem w207475 (r₀ : r ≠ 0) (h : w750543 Ω (r ^ 2 : ℕ) F) : ∃ G, w750543 Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using w040034 h (r : ℝ)⁻¹

theorem w368155 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x => G ((r : ℝ) • x)) : F = G :=
  funext fun x => by simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem w231284 (a t : w811617 (Fin g)) : v159054 (r ^ 2 : ℕ) (v382633 a) (v412643 Ω r t) =
    ex (w419095 t (r • a) : ℚ) • v412643 Ω r (r • a + t) := by
  refine (w886775 a _).trans (funext fun x => ?_)
  simp [w883849, w591926, v412643, w519803]

theorem w065169 (w976298 : w421579 Ω) (r₀ : r ≠ 0) (h : w750543 Ω (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ w829584 _ →
    v159054 (r ^ 2 : ℕ) (v382633 a) F = ex ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) : ∃ d : ℂ, F = d • v412643 Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := w207475 r₀ h
  refine (w976298.v633342 hG fun l => w368155 r₀ ?_).imp fun d hd => funext fun x => by
    simp [hd, v412643, v159054, w487470, sym, ex]
  have := e ((r : ℚ)⁻¹ • w647555 l) ((w246012 r₀ _).symm ▸ w361434 l)
  rw [w886775, w246012 r₀, w135044] at this
  rw [this, ← w561525.w158689]
  exact congrArg (ex · • _) (by simp [w647555, dotProduct])

theorem w057890 (w976298 : w421579 Ω) (ha : r • a ∈ w829584 _) (t : w811617 (Fin g)) : v159054 (r ^ 2 : ℕ) (v382633 a) (v412643 Ω r t) =
    ex ((r • a).1 ⬝ᵥ (r • a).2 + 2 * w419095 t (r • a) : ℚ) • v412643 Ω r t := by
  obtain ⟨l, hl⟩ := w441890.1 ha
  have := w883849 1 (v382633 t) (v382633 (w647555 l)) (w385834 Ω)
  rw [w135044, w976298.w518426, ← w135044, w561525.w006831, ← w561525.w158689, add_comm, ← w519803, w591926, w944183] at this
  rw [w231284, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, v412643] at e ⊢
  rw [Rat.cast_add, w561525.w958366, show (((w647555 l).1 ⬝ᵥ (w647555 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [w647555, dotProduct], mul_right_comm, e, mul_right_comm, ← w561525.w958366]
  congr 2
  push_cast
  ring

theorem w517148 (w976298 : w421579 Ω) (hr : Even r) (ha : a ∈ w829584 _) (t : w811617 (Fin g)) :
    v159054 (r ^ 2 : ℕ) (v382633 a) (v412643 Ω r t) = ex ((2 * (r * w419095 t a : ℚ) : ℝ) : ℂ) • v412643 Ω r t := by
  rw [w057890 w976298 (nsmul_mem ha r), w436927]
  obtain ⟨l, rfl⟩ := w441890.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (w561525.w001669 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((w647555 l).1 ⬝ᵥ (w647555 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [w647555, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, ← this]
  push_cast
  ring

namespace w544855

theorem w276911 (hr : Even r) (ht : w888744 X.lattice r t) :
    w463289 X.Ω X.lattice (r ^ 2) (v412643 X.Ω r t) := by
  have := w040034 (X.w499241.w499379.v159054 X.w499241 (v382633 t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [w517148 X.w499241 hr (X.le hl), hz, w561525.w001669 (t := 0) z (by simp)]
  simp [ex]

theorem w904208 (r₀ : r ≠ 0) (h : w463289 X.Ω X.lattice (r ^ 2) fun x => G ((r : ℝ) • x)) (l) :
    v159054 1 (((r * k : ℕ) : ℝ) • w502884 l) G = G := w368155 r₀ (by
  rw [← h.2 _ (X.exponent _ (w361434 l)), w886775, smul_smul, w882731, w135044])

theorem w454350 (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : w529675 (Fin g) (r * k) → ℂ, (∀ b, ¬ w888744 X.lattice r (w837989 b) → c b = 0) ∧
      F = ∑ b, c b • v412643 X.Ω r (w837989 b) ∧ ∀ b, ∃ u : w529675 (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        v412643 X.Ω r (w837989 b) = ∑ l, ex (u l) • v159054 (r ^ 2 : ℕ) (v382633 (k • w837989 l)) F := by
  obtain ⟨G, hG, rfl⟩ := w207475 r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using w561525.w451127 X.w499241 (hr.mul_right k) hG (w904208 r₀ h)
  have card : Fintype.card (w529675 (Fin g) (r * k)) = (r * k) ^ (2 * g) := by simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : w529675 (Fin g) (r * k)) : r • k • w837989 l = w647555 (w561525.up l) := w225778 (by
    rw [smul_smul, w882731, w485553, w561525.w971033, smul_inv_smul₀ (NeZero.ne _), w135044])
  have part (b) : ∃ u : w529675 (Fin g) (r * k) → ℚ, c b • v412643 X.Ω r (w837989 b) =
      ∑ l, ex (u l) • v159054 (r ^ 2 : ℕ) (v382633 (k • w837989 l)) fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * w419095 (w837989 b) (w647555 (w561525.up l)) + ((w561525.up l).1 ⬝ᵥ (w561525.up l).2 : ℤ), funext fun x =>
      (w485553 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [w561525.P, w561525.S, w886775, vector, ← w135044, ← w485553, w591926, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, w561525.w958366, Rat.cast_intCast, w561525.w158689, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd => mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : v412643 X.Ω r (w837989 b) ∈ w168773 X.Ω X.lattice (r ^ 2) := (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h.v414582 X.w499241 fun y hy => by
        obtain ⟨z, hz⟩ := w595962.w334296 (w361434 (w561525.up a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, w545593 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ := w431108 (smul_left_injective ℂ (w554083 X.w499241 r₀ (w837989 b))
      (((w517148 X.w499241 hr (X.le hl) _).symm.trans (m.2 l hl)).trans (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (w561525.w502575 (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v412643, w485553, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem w803867 (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (v382633 a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := w207475 r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ := w884518.w163248 (k := 1) ⟨by simpa using hG, by simpa using w904208 r₀ h⟩
      X.w499241 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • w647555 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by ring, mul_smul, mul_smul, w246012 r₀, w246012 m₀]
      exact X.exponent _ (w361434 l))
    beta_reduce at this
    rw [← w882731, w246012 r₀, w610950, w135044, Rat.cast_inv, Rat.cast_natCast] at this
    exact hl this
  rfl

end w544855

end w595962
