import P.M46261
import P.M04867
import P.M55301
import P.M07836

section

open w403962.w732699
namespace w595962

open Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : w340506 (Fin g) →
    ℂ} {a a' l t : w882018 (Fin g)} {n : ℕ}

abbrev w426401 (g : ℕ) : Type := w882018 (Fin g) ⧸ w429632 (Fin g)

def w891620 (σ : RingAut ℂ) (u : AddMonoid.End (w426401 g)) (F F' : w340506 (Fin g) → ℂ) :
    Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ w429632 _ → w492574 u (2 * n) a a' →
    σ (F (w940000 a)) = F' (w940000 a')

def w451685 (σ : RingAut ℂ) (u : AddMonoid.End (w426401 g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ w429632 _ → n • b ∈ w429632 _ →
    w492574 u (2 * n) a a' → w492574 u (2 * n) b b' →
    σ (w244397 (w126535 a b : ℚ)) = w244397 (w126535 a' b' : ℚ)

theorem w492574.v652722 {u : AddMonoid.End (w426401 g)} {m : ℕ} (h : w492574 u m a a')
    (m₀ : m ≠ 0)
    (ha : n • a ∈ w429632 _) : n • a' ∈ w429632 _ := by
  have k : ∀ x : w882018 (Fin g),
    (n * m) • (((m : ℚ)⁻¹ • x : w882018 (Fin g)) : w426401 g) =
    (n • x : w882018 (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem w499527 (u : AddMonoid.End (w426401 g)) (n₀ : n ≠ 0) (a : w882018 (Fin g)) :
    ∃ a', w492574 u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : w882018 (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [w492574, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem w788540 (a b : w882018 (Fin g)) :
    ((w040172 (w940000 a) (w940000 b) : ℝ) : ℂ) = (w126535 a b : ℚ) := by
  simp [w040172, w126535, w940000, dotProduct]

private theorem w164959 (a : w882018 (Fin g)) :
    ((2 : ℕ) : ℝ) • w940000 a = w940000 (2 • a) := by
  ext <;> simp [w940000]

private theorem w639579 (c d : ℕ) (a b : w882018 (Fin g)) :
    w126535 (c • a) (d • b) = c * d * w126535 a b := by
  simp only [w126535, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem w128056 {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : w244397 x = w244397 y := by
  rw [h, Rat.cast_add, w928827, show ((2 * z : ℚ) : ℂ) = 2 * z by
    push_cast; rfl, w487193, mul_one]

private theorem w046981 (a b : w882018 (Fin g)) (F : w340506 (Fin g) → ℂ) :
    w360844 1 (w940000 a) (w360844 1 (w940000 b) F) = w244397
      (w126535 b a : ℚ) • w360844 1 (w940000 (a + b)) F := by
  rw [w089151, w146870, w788540,
    Complex.ofReal_one, one_mul]

private theorem w954390 (h : w967834 Ω (w429632 _) F)
    (hl : l ∈ w429632 _) : w360844 1 (w940000 (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : w360844 1 (w940000 l) (ε • F) = ε • w360844 1 (w940000 l) F :=
    funext fun _ => mul_left_comm _ _ _
  have z : w126535 l l = 0 := by linarith [w944183 l l]
  rw [two_nsmul, ← one_smul ℂ (w360844 _ _ _), ← w922061, ← Rat.cast_zero, ← z,
    ← w046981, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem w653714 (w976298 : w021954 Ω) (h : w967834 Ω
    (w429632 _) F) (ht : 2 • t ∈ w429632 _) :
    w463289 Ω (w429632 _) (2 ^ 2) fun x =>
      w360844 1 (w940000 t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.w360844 w976298 (w940000 t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, w903786 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • w903786 y :=
      fun y => funext fun i => by simp [w903786]
    have p : w635763 Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • w635763 Ω x := by
      rw [w635763, w635763, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := w342871 ht hl
    have : w360844 1 (w940000 (2 • l)) (w360844 1 (w940000 t) F) =
      w360844 1 (w940000 t) F := by
      conv_rhs => rw [← w954390 h hl]
      rw [w046981, w046981, add_comm, w128056 s]
      have a := w639579 2 1 t l
      have b := w639579 1 2 t l
      rw [one_smul] at a b
      rw [w944183 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [w360844, w360844, w360844, w360844, smul_add, w164959]
    congr 2
    rw [← w164959]
    simp only [w040172, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    push_cast
    ring

private theorem v607141 (U : ℕ → w882018 (Fin g) →ₗ[ℚ] w882018 (Fin g)) (hU : ∀ N,
    ∀ l ∈ w429632 _, U N l ∈ w429632 _) :
    ∃ u : AddMonoid.End (w426401 g), ∀ n ≠ 0, ∀ a a', w492574 u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ w429632 _, a' = U N a + n • l := by
  let W (N) : w426401 g →+ w426401 g :=
    QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : w426401 g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := w123647 a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (w911634 (g := g) m₀).1).1 (.of_forall fun N =>
        ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm,
          map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h =>
    (hu ((n : ℚ)⁻¹ • a : w882018 (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀),
      add_sub_cancel]

theorem w268156 (w976298 : w021954 Ω) (σ : RingAut ℂ) :
    ∃ Ω' u, w021954 Ω' ∧ w451685 σ u ∧ ∀ t, 2 • t ∈ w429632 _ →
    ∃ F', w463289 Ω' (w429632 _) (2 ^ 2) F' ∧ w891620 σ u (v412643 Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := w333486 w976298 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := v607141 U keep
  have deep : ∀ a : w882018 (Fin g), ∀ᶠ N :
    ℕ in hyperfilter ℕ, N.factorial • a ∈ w429632 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := w123647 a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ w429632 _ → l ∈ w429632 _ → ∃ z : ℤ,
    w126535 ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := w342871 hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), w639579, one_smul, ← one_smul ℕ l, w639579,
      one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := w342871 hl hm
    have w := w639579 (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine w128056 (x - y + 2 * n * n * z) ?_
    rw [w944183] at hy
    simp only [w735552, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := w499527 u (n := 2 * 2) (by decide) t
  have form := w653714 s sec (p.v652722 (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (w940000 (U N a))
  rw [w360844, w788540, hy,
    show w244397 (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg w244397 (by push_cast; ring)).trans (w487193 (4 * y)), one_mul,
      ← w146870] at shift
  have move := w046981 (U N t) ((2 * 2) • l) F
  rw [w128056 (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, w922061, one_smul,
    mul_smul,
    w954390 sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, v412643, w164959, w164959, w360844, w360844,
    w788540, w788540, Complex.ofReal_one, one_mul,
    one_mul,
    ← w146870, ← w146870, map_mul, (hU N t d).2 _ d', (hU N _ d'').1,
      map_add, map_nsmul]

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g n : ℕ} {σ τ : RingAut ℂ} {u v : AddMonoid.End (w426401 g)}
    {F G H : w340506 (Fin g) → ℂ}
  {a a' a'' : w882018 (Fin g)}

private theorem w492574.right (h : w492574 (v * u) n a a'') (k : w492574 u n a a') : w492574 v n a' a'' :=
  (congrArg v k).symm.trans h

private theorem w492574.v699857 (h : w492574 v n a a') (one : u * v = 1) : w492574 u n a' a :=
  w492574.right (one ▸ rfl) h

private theorem w891620.mul (h : w891620 τ v G H) (k : w891620 σ u F G) :
    w891620 (τ * σ) (v * u) F H := by
  intro n n₀ a a'' ha p
  obtain ⟨a', q⟩ := w499527 u (mul_ne_zero two_ne_zero n₀) a
  rw [RingAut.mul_apply, k n n₀ a a' ha q, h n n₀ a' a'' (q.v652722 (by
    positivity) ha) (p.right q)]

private theorem w891620.v308409 (h : w891620 σ u F G) (one : u * v = 1) : w891620 σ⁻¹ v G F :=
    fun n n₀ a a' ha p => by
  rw [← h n n₀ a' a (p.v652722 (by positivity) ha) (p.v699857 one)]
  exact σ.symm_apply_apply _

private theorem w451685.mul (h : w451685 τ v) (k : w451685 σ u) :
    w451685 (τ * σ) (v * u) := by
  intro n n₀ a a'' b b'' ha hb p p'
  obtain ⟨a', q⟩ := w499527 u (mul_ne_zero two_ne_zero n₀) a
  obtain ⟨b', q'⟩ := w499527 u (mul_ne_zero two_ne_zero n₀) b
  rw [RingAut.mul_apply, k n n₀ a a' b b' ha hb q q', h n n₀ a' a'' b' b'' (q.v652722 (by
    positivity) ha)
    (q'.v652722 (by positivity) hb) (p.right q) (p'.right q')]

private theorem w451685.v308409 (h : w451685 σ u) (one : u * v = 1) : w451685 σ⁻¹ v := by
  intro n n₀ a a' b b' ha hb p p'
  rw [← h n n₀ a' a b' b (p.v652722 (by positivity) ha) (p'.v652722 (by
    positivity) hb) (p.v699857 one) (p'.v699857 one)]
  exact σ.symm_apply_apply _

theorem w451685.v151862 (h : w451685 σ u) : ∃ v, u * v = 1 ∧ v * u = 1 := by
  have inj : Function.Injective u := (injective_iff_map_eq_zero u).2 fun y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := w123647 a
    have m₀ := mul_ne_zero two_ne_zero n₀
    obtain ⟨a', p⟩ := w499527 u m₀ a
    have k : ∀ x : w882018 (Fin g), (2 * n) • (((2 * n : ℕ) : ℚ)⁻¹ • x : w882018 (Fin g)) = x :=
      fun x => by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
    have mem : a' ∈ w429632 _ := by
      rw [← QuotientAddGroup.eq_zero_iff, ← k a', QuotientAddGroup.mk_nsmul, ← show _ = _ from p,
        ← map_nsmul,
        ← QuotientAddGroup.mk_nsmul, k, hy]
    have int : ∀ b ∈ w429632 _, w126535 a b ∈ AddSubgroup.zmultiples 1 :=
      fun b hb => by
      obtain ⟨b', q⟩ := w499527 u m₀ b
      obtain ⟨s, -, hs, -⟩ :=
        w342871 mem (one_smul ℕ b' ▸ q.v652722 m₀
        (nsmul_mem hb 1))
      have e := h n n₀ a a' b b' hn (nsmul_mem hb n) p q
      obtain ⟨z, hz⟩ :=
        Complex.exp_eq_one_iff.1 (show w244397 ((w126535 a b : ℚ) + (w126535 a b : ℚ)) =
        1 from σ.injective (by
        rw [w928827, map_mul, e, hs, ← w928827, ← two_mul, Rat.cast_intCast,
          w487193, map_one]))
      refine ⟨z, (zsmul_one z).trans (Rat.cast_injective (α := ℂ)
        (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_))⟩
      rw [Rat.cast_intCast]
      linear_combination -hz
    have unit : ∀ i, (Pi.single i 1 : Fin g → ℚ) ∈ AddSubgroup.pi Set.univ fun _ =>
      AddSubgroup.zmultiples 1 :=
      fun i => AddSubgroup.single_mem_pi i _ |>.2 fun _ => AddSubgroup.mem_zmultiples 1
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨fun i _ => ?_, fun i _ => ?_⟩
    · simpa [w126535] using int (0, Pi.single i 1) ⟨zero_mem _, unit i⟩
    · simpa [w126535] using int (Pi.single i 1, 0) ⟨unit i, zero_mem _⟩
  have w069986 : Function.Surjective u := fun y => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨n, n₀, hn⟩ := w123647 a
    exact (((w911634 (g := g) n₀).1.injOn_iff_bijOn_of_mapsTo (f := u) fun y
      (hy : n • y = 0) =>
      show n • u y = 0 by rw [← map_nsmul, hy, map_zero]).1 inj.injOn).surjOn
        ((QuotientAddGroup.eq_zero_iff _).2 hn : n • (a : w426401 g) = 0) |>.imp fun _ =>
          And.right
  let e := AddEquiv.ofBijective u ⟨inj, w069986⟩
  exact ⟨e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩

private theorem w081029 {I : Type} (s : Finset I) (x : I → ℚ) :
    w244397 (∑ i ∈ s, x i : ℚ) = ∏ i ∈ s, w244397 (x i) := by
  simp only [w244397, Rat.cast_sum, Finset.mul_sum, Complex.exp_sum]

private theorem w738999 {h : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    [MulAction (RingAut ℂ) I]
    (ε : Fin h ≃ Fin g × I) {Ω : I → Matrix (Fin g) (Fin g) ℂ} (w976298 : ∀ i, w021954 (Ω i))
    (m : RingAut ℂ → I → AddMonoid.End (w426401 g)) (one : ∀ i, m 1 i = 1)
    (mul : ∀ σ τ i, m (σ * τ) i = m σ i * m τ (σ⁻¹ • i)) (pair : ∀ σ i, w451685 σ (m σ i))
    {F : I → w340506 (Fin g) → ℂ} (F₀ : ∀ i, F i ≠ 0) (form : ∀ i,
      w463289 (Ω i) (w429632 _) (2 ^ 2) (F i))
    (conj : ∀ σ i, ∃ G, w463289 (Ω i) (w429632 _) (2 ^ 2) G ∧
      w891620 σ (m σ i) (F (σ⁻¹ • i)) G) :
    ∃ Y : w544855 h 1 ⊤,
      {y : I → w426401 g | ∀ σ i, m σ i (y (σ⁻¹ • i)) = y i}.encard ≤ Y.v144756.encard := by
  obtain ⟨Q, hQ⟩ := w840369 ε
  obtain ⟨A, hA⟩ : ∃ A : RingAut ℂ → AddMonoid.End (w426401 h), ∀ σ y i,
    Q (A σ y) i = m σ i (Q y (σ⁻¹ • i)) :=
    ⟨fun σ => Q.symm.toAddMonoidHom.comp ((AddMonoidHom.pi fun i => (m σ i).comp
      (Pi.evalAddMonoidHom (fun _ => w426401 g) (σ⁻¹ • i))).comp Q.toAddMonoidHom),
      fun σ y i => congrFun (Q.apply_symm_apply _) i⟩
  have w727026 : ∀ {σ n a a'}, w492574 (A σ) n a a' → ∀ i,
      w492574 (m σ i) n (v820865 ε (σ⁻¹ • i) a) (v820865 ε i a') := fun {σ n a a'} p i => by
    have := hA σ ((n : ℚ)⁻¹ • a : w882018 (Fin h)) i
    rw [show _ = _ from p, hQ, hQ] at this
    exact this.symm
  have mem : ∀ {n : ℕ} {a}, n • a ∈ w429632 (Fin h) → ∀ i,
    n • v820865 ε i a ∈ w429632 (Fin g) := fun k i =>
    ⟨fun _ _ => k.1 _ trivial, fun _ _ => k.2 _ trivial⟩
  choose G hG carry using conj
  refine ⟨⟨w141948 ε Ω, w429632 _, ⟨⟨fun σ => A σ, AddMonoidHom.ext fun y =>
    Q.injective (funext fun i => ?_)⟩,
    fun σ τ => AddMonoidHom.ext fun y => Q.injective (funext fun i => ?_)⟩,
      w730365 ε w976298, one_ne_zero,
    le_rfl, fun l hl => nsmul_mem hl 1, fun σ a b => ?_, fun σ =>
      ⟨2, two_ne_zero, _, w455729 ε F₀, _,
      w844408 ε form, w844408 ε (hG σ), fun a => ?_⟩⟩,
    Set.encard_le_encard_of_injOn (f := Q.symm) (fun y hy σ => Q.injective (funext fun i =>
      ?_)) Q.symm.injective.injOn⟩
  · exact (hA 1 y i).trans (by rw [one, inv_one, one_smul]; rfl)
  · refine (hA (σ * τ) y i).trans (Eq.trans ?_ (hA σ (A τ y) i).symm)
    rw [hA, mul, _root_.mul_inv_rev, mul_smul]
    rfl
  · obtain ⟨n, n₀, ha⟩ := w123647 a
    obtain ⟨k, k₀, hb⟩ := w123647 b
    refine ⟨2 * (n * k), by positivity, fun a' b' p q => ?_⟩
    rw [w845043 ε, w845043 ε, w081029, w081029, map_prod,
      ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => pair σ i _ (by positivity) _ _ _ _
      (mem (mul_nsmul a n k ▸ nsmul_mem ha k) _) (mem (mul_smul n k b ▸ nsmul_mem hb n) _)
        (w727026 p i) (w727026 q i)
  · obtain ⟨n, n₀, ha⟩ := w123647 a
    refine ⟨2 * n, by positivity, fun a' p => ?_⟩
    rw [map_prod, ← Equiv.prod_comp (MulAction.toPerm σ.1⁻¹)]
    exact Finset.prod_congr rfl fun i _ => carry σ i n n₀ _ _ (mem ha _) (w727026 p i)
  · exact (hA σ _ i).trans (by rw [Q.apply_symm_apply, hy])

theorem w422864 : w482153 := by
  classical
  rintro g Γ ⟨Ω₀, L, α, s₀, k₀, le, ge, pairing, conjugate⟩ index
  obtain rfl : L = w429632 _ := le.antisymm fun l hl => one_smul ℕ l ▸ ge l hl
  set X : w544855 g 1 Γ := ⟨Ω₀, _, α, s₀, k₀, le, ge, pairing, conjugate⟩
  have := Subgroup.fintypeOfIndexNeZero index
  choose Ω u w976298 pair coord using fun i : RingAut ℂ ⧸ Γ => w268156 s₀ i.out
  choose v right left using fun i => (pair i).v151862
  have transport : ∀ i F, w463289 Ω₀ (w429632 _) (2 ^ 2) F →
      ∃ G, w463289 (Ω i) (w429632 _) (2 ^ 2) G ∧ w891620 i.out (u i) F G :=
        fun i F hF => by
    obtain ⟨c, -, rfl, -⟩ := X.w454350 two_ne_zero even_two hF
    choose G hG carry using fun b : v892385 (Fin g) (2 * 1) =>
      coord i (w560311 b) (w664965 two_ne_zero b)
    refine ⟨∑ b, i.out (c b) • G b, (w168773 _ _ _).sum_mem fun b _ =>
      (w168773 _ _ _).smul_mem _ (hG b),
      fun n n₀ a a' ha p => ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (carry b n n₀ a a' ha p)
  let γ (σ : RingAut ℂ) (i : RingAut ℂ ⧸ Γ) : Γ :=
    ⟨i.out⁻¹ * (σ * (σ⁻¹ • i).out), QuotientGroup.eq.1 (by
    rw [← smul_eq_mul, MulAction.Quotient.coe_smul_out, smul_inv_smul, QuotientGroup.out_eq'])⟩
  have split : ∀ σ i, i.out * ((γ σ i).1 * (σ⁻¹ • i).out⁻¹) = σ := fun σ i => by simp [γ, mul_assoc]
  obtain ⟨ρ, hρ, -⟩ := X.w917216 two_ne_zero even_two
  have base : w463289 Ω₀ (w429632 _) (2 ^ 2) (v412643 Ω₀ 2 0) :=
    X.w276911 even_two fun l _ => ⟨0, by simp [w126535]⟩
  choose F form carry using fun i => transport i _ base
  obtain ⟨Y, hY⟩ := w738999 (finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr
    (Finite.equivFinOfCardEq Γ.index_eq_card.symm).symm)) w976298 (fun σ i =>
      u i * (α (γ σ i) * v (σ⁻¹ • i)))
    (fun i => by rw [show γ 1 i = 1 from Subtype.ext (by simp [γ]), map_one, one_mul, inv_one,
      one_smul, right])
    (fun σ τ i => by
      rw [show γ (σ * τ) i = γ σ i * γ τ (σ⁻¹ • i) from Subtype.ext (by
        simp [γ, mul_assoc, mul_smul]), map_mul,
        mul_assoc (u i), mul_assoc (α _) (v _), ← mul_assoc (v _), left, one_mul,
          _root_.mul_inv_rev, mul_smul,
        mul_assoc])
    (fun σ i => (congrArg (w451685 · _) (split σ i)).mp ((pair i).mul (w451685.mul
      (fun _ n₀ _ _ _ _ => X.w594212 n₀) ((pair _).v308409 (right _)))))
    (fun i z => w554083 s₀ two_ne_zero 0 (w416337 s₀ base.1 fun a => by
      obtain ⟨n, n₀, ha⟩ := w123647 a
      obtain ⟨a', p⟩ := w499527 (u i) (mul_ne_zero two_ne_zero n₀) a
      exact (map_eq_zero i.out).1 ((carry i n n₀ a a' ha p).trans (congrFun z _)))) form fun σ i =>
    (transport i _ (ρ (γ σ i) ⟨_, base⟩).2).imp fun G k =>
      ⟨k.1, (congrArg (w891620 · _ _ _) (split σ i)).mp
      (k.2.mul (w891620.mul (fun _ n₀ _ _ => X.w134051 (ρ (γ σ i) ⟨_, base⟩).2 (hρ _ _) n₀)
        ((carry _).v308409 (right _))))⟩
  refine ⟨Y, le_trans ?_ hY⟩
  refine Set.encard_le_encard_of_injOn (f := fun y i => u i y) (fun y hy σ i => congrArg (u i)
    ((congrArg (α _) (DFunLike.congr_fun (left _) y)).trans (hy _))) fun x _ y _ e => ?_
  exact (DFunLike.congr_fun (left default) x).symm.trans
    ((congrArg (v default) (congrFun e default)).trans
    (DFunLike.congr_fun (left default) y))

end w595962

end
