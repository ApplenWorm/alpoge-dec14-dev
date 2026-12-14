import P.M47078
import P.M72208
import P.M13217

namespace w595962.v748001

open w242173.K w123946 w892023 w239205.T

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : v748001 g k C Γ)

private theorem w211539 {F : V (Fin g) → ℂ} (h : X.v907411 F) :
    w463289 X.Ω (X.map.comp (w598374 g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, w443008⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, w024670, w371225, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (w443008 _ hl) (16 • a), v159054, v159054, smul_add, w127752, w066929]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure w408901 (Y : w544855 g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (v382633 a) = 0
  w751708 : ∀ σ (a a' : w811617 (Fin g)), Y.action σ a = a' ↔ X.action σ (X.map (v382633 a)) = X.map (v382633 a')

theorem w840024 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, v382633 a = x :=
  w084821 n₀ (w118873.2 (X.integral _ h))

theorem w361651 : ∃ Y, X.w408901 Y := by
  let π := X.map.comp (w598374 g)
  have up (l) (hl : l ∈ w829584 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := w663529.w495393.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) : ∃ n : ℕ, n ≠ 0 ∧ X.map (n • v382633 a) = 0 ∧ X.map (n • v382633 b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := w663529.w876982 a
    obtain ⟨n, n₀, hn⟩ := w663529.w876982 b
    have e {c} {m : ℕ} (h : m • c ∈ w829584 (Fin g)) : X.map ((k * m) • v382633 c) = 0 := by
      rw [← up _ h, ← mul_smul, map_nsmul, map_nsmul]
      rfl
    exact ⟨k * m * n, by simp [X.ne_zero, m₀, n₀], w298080 (e hm) (dvd_mul_right _ _),
      w298080 (e hn) ⟨m, by ring⟩⟩
  have rat {n : ℕ} (n₀ : n ≠ 0) {y} (h : n • y = 0) : ∃ a, y = π a := by
    obtain ⟨x, rfl⟩ := X.surjective y
    obtain ⟨a, rfl⟩ := X.w840024 n₀ ((map_nsmul _ _ _).trans h)
    exact ⟨a, rfl⟩
  have image (σ a) : ∃ a', X.action σ (π a) = π a' := (order a a).elim fun n h =>
    rat h.1 (by rw [← map_nsmul, ← map_zero (X.action σ), ← h.2.1, map_nsmul X.map]; rfl)
  obtain ⟨Φ, hΦ⟩ := w357067.w664428.w480444 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action) (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : w811617 (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have w727026 {σ n a a'} (h : w492574 (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • v382633 a)) = X.map ((n : ℝ)⁻¹ • v382633 a') := by
    simpa [π, w598374, w610950] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.w499241, X.ne_zero, fun a h => w663529.w495393.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := w727026 h
    replace h' := w727026 h'
    rw [← w067903 n₀ (v382633 a), ← mul_smul] at ha
    rw [← w067903 n₀ (v382633 b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← w134848, ← w134848, ← w067903 n₀ (v382633 a),
      ← w067903 n₀ (v382633 b), ← w067903 n₀ (v382633 a'), ← w067903 n₀ (v382633 b')]
    generalize (_ : ℝ) • v382633 a = x, (_ : ℝ) • v382633 b = y, (_ : ℝ) • v382633 a' = x', (_ : ℝ) • v382633 b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) : X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := w181545 (show X.map (U x - x') = 0 by rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((w591505 (hU y hb).1 _).2 hb)
    obtain ⟨v, w573381⟩ := w181545 ((w591505 h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, w561525.w728276] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, w561525.w668331, w127752, w066929] at e hu w573381 ⊢
    refine ((congrArg (fun t => σ.1 (ex t)) (by push_cast; ring)).trans e).trans (w561525.w001669 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu, ← w573381]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.w848908 σ 0
    refine ⟨16, by norm_num, _, fun z => ?_, _, X.w211539 (w415959 0), X.w211539 hF, fun a => ?_⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 (X.w499241.w937067 (m := 2) (by decide) (by decide) 0)
      have e : v749107 (0 : w529675 (Fin g) (16 * k)) = 0 := by ext <;> simp [v749107]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • v749107 b)
      rw [w067903 (by norm_num), v414582, e, if_pos (show w101243 _ _ from fun l _ => ⟨0, by simp [sym]⟩),
        w561525.w540329] at this
      exact hb (by simp [w242173.K.v821038, v159054, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, w067903 N₀] using c N _ _ N₀ (by rwa [sq, mul_smul, w067903 N₀]) (w727026 h)

noncomputable def v563462 {t : ℕ} (t₀ : t ≠ 0) : v748001 g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  w499241 := X.w499241
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (w067903 t₀ a)⟩
  integral a h := X.integral a (by rw [← w067903 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (w067903 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← w067903 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U => Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)), (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : w544855 g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.w408901 Y)
include h

theorem w408901.w397249 {F : V (Fin g) → ℂ} : w463289 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.v563462 t₀).v907411 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : v159054 ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      v159054 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [v159054, v159054, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ, w561525.w370283, w561525.w542873]
    congr 2
    push_cast
    ring
  rw [w463289, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using w040034 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (w067903 t₀ _))).trans ((h.mem_iff l).1 hl))) _)⟩
  · have := w040034 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a => congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.w840024 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : v382633 b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← w067903 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem w408901.w175774 {ι : Type} {ψ : ι → V (Fin g) → ℂ}
    (form : ∀ i, w463289 Y.Ω Y.lattice ((16 * t) ^ 2) (ψ i))
    (w223354 : ∀ F, w463289 Y.Ω Y.lattice ((16 * t) ^ 2) F → F ∈ Submodule.span ℂ (Set.range ψ))
    (fixed : ∀ σ i, w276763 σ.1 (Y.action σ) (ψ i) (ψ i)) :
    (X.v563462 t₀).w528823 fun i a => ψ i (((16 * t : ℕ) : ℝ)⁻¹ • a) := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  refine ⟨fun i => (h.w397249 t₀).1 (by simpa only [inv_smul_smul₀ s₀] using form i),
    fun σ i n a a' n₀ ha e => ?_, fun b => ?_⟩
  · have ha' := (w591505 e _).2 ha
    obtain ⟨x, hx⟩ := X.w840024 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha)
    obtain ⟨x', hx'⟩ := X.w840024 (pow_ne_zero 2 n₀) ((congrArg _ (smul_comm _ _ _)).trans ha')
    have value {a : V (Fin g)} {x} (hx : v382633 x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = v382633 (n • x) := by
      rw [w882731, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, w882731, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : w492574 (Y.action σ) n (n • x) (n • x') := by
      rw [w492574, smul_comm, smul_comm _ n, w246012 n₀, w246012 n₀, h.w751708, hx, hx']
      exact e
    obtain ⟨y, hy⟩ := Y.w292467 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.v305604 (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.w334296 hl (move.v891801 n₀ mem)
    beta_reduce
    rw [value hx, value hx', w544855.w134051 (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (v382633 (n • x')), v159054, w519803, w591926, w545593, ← w436927, hz,
      w561525.w001669 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), w561525.w287139, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (w223354 _ ((h.w397249 t₀).2 (w415959 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.v563462 t₀).v414582 b) ▸ this

end w595962.v748001
