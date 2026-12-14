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
import P.M52004
import P.M46843
import P.M62946

set_option linter.unusedSectionVars false
open Module Matrix w242173.K w123946 w892023 w217432
noncomputable section
namespace w357067.K

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : w870640}
  {ε : w340002 →+* PadicAlgCl p} {E : ℚ → w340002} {θ θ' : w811617 n → w340002} {Φ Φ' : w696799 L n} {τ : v419327 L}

theorem w202419 {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : w811617 n} (h : m • a ∈ w829584 n) :
    ∃ (b : w529675 n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : w811617 n → k}, w392597 E θ →
      θ a = E s * θ (w837989 b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ := w136695.w230604.1 (show (m * c) • a ∈ w829584 n by rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := w136695.w924620 z e
  exact ⟨b, _, fun k => (congrArg _ (add_sub_cancel _ _).symm).trans (k.w178655.w443008 (w837989 b) _ l)⟩

theorem w472819 {a a' : w811617 n} {N : ℕ} (e : Φ τ a = a') (h : N • a ∈ w829584 n) : N • a' ∈ w829584 n := by
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at h ⊢
  rw [← e, ← map_nsmul, h, map_zero]

theorem w295732 (h : w392597 E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [w136695.w265309 h.w178655]
    | succ N ih => rw [pow_succ, ih, ← h.w178655.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    w136695.w289849 h.w178655] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

theorem w976643 {k : Type} [Field k] {E : ℚ → k} {θ : w811617 n → k} (h : w392597 E θ) (s : w467740 θ) {a : w811617 n}
    (d : w157196 a) : ∃ b, w972854 4 E θ a b ≠ 0 := by
  obtain ⟨j, d⟩ := d
  obtain ⟨l, l₁, l₂⟩ := s (4 • a) ⟨j, by rw [smul_comm]; exact nsmul_mem d 4⟩
  obtain ⟨w, e⟩ := w136695.w230604.1 (show 4 • l ∈ w829584 n by
    rw [show 4 = 2 * 2 from rfl, mul_smul]; exact nsmul_mem l₁ 2)
  obtain ⟨b, o, -⟩ := w136695.w924620 four_ne_zero e
  have := h.w178655.w443008 (4 • a + w837989 b) _ o
  rw [add_assoc, add_sub_cancel] at this
  exact ⟨b, mul_ne_zero (w136695.w506093 h.w178655 _) (right_ne_zero_of_mul (this.symm.trans_ne l₂))⟩

section
variable {R : Subring w340002} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔ ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem w191815 : (2 : F) ≠ 0 := fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem w493697 (h : w392597 E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : w340002} (m0 : m ≠ 0)
    (b : ∀ b : w529675 n r, ‖ε (θ (w837989 b) / m)‖ ≤ 1) : ∃ ϑ : w811617 n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    w191815 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ := (h.le ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ := w202419 z ((by norm_num : 2 ∣ 8).trans d) (w136695.w454351 two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow, w295732 h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem w751077 (f : w963085 ε q τ.1) (y : R) : ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : w340002) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem w388169 {ι : Type} (q₀ : q ≠ 0) (f : w963085 ε q τ.1) {x x' : ι → R} {κ : w340002}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have w525533 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := w751077 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, w525533⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := w751077 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, w525533⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

omit t in
theorem w602284 {e : ℚ → R} {ϑ : w811617 n → R} {m : w340002} (m0 : m ≠ 0) (he : ∀ s, E s = e s)
    (hθ : ∀ a, θ a = m * ϑ a) (k : w392597 (fun s => ρ (e s)) fun a => ρ (ϑ a)) (s : w467740 fun a => ρ (ϑ a))
    (c : v405338 E θ Φ) (q₀ : q ≠ 0) (f : w963085 ε q τ.1) {a a' : w811617 n} (d : w157196 a) (u : Φ τ a = a') :
    ∃ c, c ≠ 0 ∧ ∀ b, w972854 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b ^ q =
      c * w972854 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a' b := by
  obtain ⟨x, v, v'⟩ : ∃ x : w811617 n → w529675 n 4 → R,
      (∀ a b, w972854 4 (fun s => ρ (e s)) (fun a => ρ (ϑ a)) a b = ρ (x a b)) ∧
        ∀ a b, w972854 4 E θ a b = m * x a b :=
    ⟨fun a b => e (w419095 (w837989 b) (4 • a)) * ϑ (4 • a + w837989 b), fun a b => (map_mul ρ _ _).symm, fun a b => by
      rw [w972854, he, hθ, mul_left_comm, MulMemClass.coe_mul]⟩
  obtain ⟨w, -, hw⟩ := c τ a a' u
  have tm := (_root_.map_ne_zero τ.1).2 m0
  simp only [v]
  refine w388169 hR hρ q₀ f (κ := w * m / τ.1 m) (fun b => ?_) (by simpa only [v] using w976643 k s d)
    (by simpa only [v] using w976643 k s (d.imp fun j => w472819 u))
  have := congrFun hw b
  rw [Pi.smul_apply, v', v', map_mul, smul_eq_mul] at this
  rw [div_mul_eq_mul_div, eq_div_iff tm, mul_comm, this, mul_assoc]

theorem w032864 (h : w392597 E θ) (d : 8 ∣ r) (z : r ≠ 0) (u : w161820 ε fun b : w529675 n r => θ (w837989 b)) :
    ∃ (m : w340002) (ϑ : w811617 n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧ w313887 fun b : w529675 n r => ρ (ϑ (w837989 b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, w382937⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := w493697 hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact w382937 b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (w837989 b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem w244520 {R : Subring w340002} {F : Type} [Field F] (ρ : R →+* F) (h : w392597 E θ) {e : ℚ → R} {ϑ : w811617 n → R}
    {m : w340002} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    w392597 (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  w392597.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

variable (h : w392597 E θ) (c : v405338 E θ Φ) (t : p ≠ 2) (d : 8 ∣ r) (z : r ≠ 0)
  (u : w161820 ε fun b : w529675 n r => θ (w837989 b))
include h c t d z u

theorem w420304 (f : w963085 ε 1 τ.1) (j : ℕ) (y) (hy : 2 ^ j • y = 0) : Φ τ y = y := by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := w663529.v485645 ε
  obtain ⟨m, ϑ, m0, hθ, w794211⟩ := w032864 hR hρ t h d z u
  let e (s : ℚ) : R := ⟨E s, (hR _).2 (w295732 h s).le⟩
  have k := w244520 ρ h (e := e) m0 (fun _ => rfl) hθ
  have t' := w191815 (F := F) t
  have s := k.v657442 t' d z w794211
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨a', e'⟩ := QuotientAddGroup.mk_surjective (Φ τ a)
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
  obtain ⟨w, w579066, hw⟩ := w602284 hR hρ m0 (fun _ => rfl) hθ k s c one_ne_zero f ⟨j, hy⟩ e'.symm
  obtain ⟨A, B, o⟩ := w199536 k k t' s s ⟨1, one_ne_zero, (one_smul _ _).symm⟩ j
  have a₁ := ((o a hy).2 a ⟨j, hy⟩).1 ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  have a₂ := ((o a hy).2 a' ⟨j, w472819 e'.symm hy⟩).1
    ⟨w, w579066, funext fun b => (pow_one _).symm.trans (hw b)⟩
  rw [← e', QuotientAddGroup.eq_iff_sub_mem]
  simpa using sub_mem a₂ a₁

end w357067.K

end
