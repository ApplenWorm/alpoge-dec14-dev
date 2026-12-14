import P.M55301
import P.M19408
import P.M57593
import P.M14781

section

open w403962.w864268 w403962.w393261 w403962.w732699
namespace w595962.v748001

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : v748001 g k C Γ)

private theorem w211539 {F : w340506 (Fin g) → ℂ} (h : X.v907411 F) :
    w463289 X.Ω (X.map.comp (v387152 g)).ker (16 ^ 2) fun a => F (16 • a) := by
  obtain ⟨⟨f, hf, e⟩, w443008⟩ := h
  refine ⟨⟨fun z => f ((16 : ℂ) • z), by fun_prop, fun a => ?_⟩, fun l hl =>
    funext fun a => ?_⟩
  · simp only [e, ← Nat.cast_smul_eq_nsmul ℝ, Prod.smul_fst, w985513, w731808,
      smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    congr 2
    push_cast
    ring
  rw [← congrFun (w443008 _ hl) (16 • a), w360844, w360844, smul_add,
    w941737, w537319]
  congr 2
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_num
  rfl

structure w408901 (Y : w544855 g k Γ) : Prop where
  period : Y.Ω = X.Ω
  mem_iff : ∀ a, a ∈ Y.lattice ↔ X.map (w940000 a) = 0
  w751708 : ∀ σ (a a' : w882018 (Fin g)), Y.action σ a = a' ↔
    X.action σ (X.map (w940000 a)) = X.map (w940000 a')

theorem w840024 {n : ℕ} (n₀ : n ≠ 0) {x} (h : X.map (n • x) = 0) : ∃ a, w940000 a = x :=
  w270022 n₀ (w467943.2 (X.integral _ h))

theorem w361651 : ∃ Y, X.w408901 Y := by
  let π := X.map.comp (v387152 g)
  have up (l) (hl : l ∈ w429632 (Fin g)) : π (k • l) = 0 := by
    obtain ⟨m, hm⟩ := w145018.1 hl
    rw [map_nsmul, ← X.exponent m, map_nsmul, ← hm]
    rfl
  have order (a b) :
    ∃ n : ℕ, n ≠ 0 ∧ X.map (n • w940000 a) = 0 ∧ X.map (n • w940000 b) = 0 := by
    obtain ⟨m, m₀, hm⟩ := w123647 a
    obtain ⟨n, n₀, hn⟩ := w123647 b
    have e {c} {m : ℕ} (h : m • c ∈ w429632 (Fin g)) :
      X.map ((k * m) • w940000 c) = 0 := by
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
  obtain ⟨Φ, hΦ⟩ :=
    w552837.w576684 ((Module.toAddMonoidEnd _ C).toMonoidHom.comp X.action)
    (fun _ : Unit => π) π.ker
    (fun a h => h ()) (fun σ a => (image σ a).imp fun _ h _ => h)
    fun σ a h => ⟨0, zero_mem _, fun _ => by rw [show π a = 0 from h, map_zero, map_zero]⟩
  have action (σ) (a a' : w882018 (Fin g)) : Φ σ a = a' ↔ X.action σ (π a) = π a' := by
    refine ⟨fun h => ?_, fun h => hΦ σ _ _ fun _ => h⟩
    obtain ⟨b, hb⟩ := image σ a
    have := QuotientAddGroup.eq_iff_sub_mem.1 ((hΦ σ _ _ fun _ => hb).symm.trans h)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at this
    exact hb.trans this
  have w727026 {σ n a a'} (h : w492574 (Φ σ) n a a') :
      X.action σ (X.map ((n : ℝ)⁻¹ • w940000 a)) = X.map ((n : ℝ)⁻¹ • w940000 a') := by
    simpa [π, v387152, w610950] using (action _ _ _).1 h
  refine ⟨⟨X.Ω, π.ker, Φ, X.w499241, X.ne_zero, fun a h =>
    w145018.2 (X.integral _ h), up, fun σ a b => ?_,
    fun σ => ?_⟩, rfl, fun _ => Iff.rfl, action⟩
  · obtain ⟨N, N₀, ha, hb⟩ := order a b
    have n₀ : 8 * N ≠ 0 := by omega
    refine ⟨8 * N, n₀, fun a' b' h h' => ?_⟩
    obtain ⟨F, -, -, law⟩ := X.conjugate σ
    obtain ⟨U, d, hU⟩ := law (N * (8 * N)) (by positivity)
    replace h := w727026 h
    replace h' := w727026 h'
    rw [← w067903 n₀ (w940000 a), ← mul_smul] at ha
    rw [← w067903 n₀ (w940000 b), ← mul_smul] at hb
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast, ← w333700,
      ← w333700, ← w067903 n₀ (w940000 a),
      ← w067903 n₀ (w940000 b), ← w067903 n₀ (w940000 a'),
        ← w067903 n₀ (w940000 b')]
    generalize (_ : ℝ) • w940000 a = x, (_ : ℝ) • w940000 b = y,
      (_ : ℝ) • w940000 a' = x', (_ : ℝ) • w940000 b' = y' at ha hb h h'
    have mul {z} (hz : X.map ((N * (8 * N)) • z) = 0) :
      X.map ((N * (8 * N)) • (2 * N) • z) = 0 := by
      rw [smul_comm, map_nsmul, hz, smul_zero]
    have e := (hU _ (mul ha)).2.2 _ (mul hb)
    obtain ⟨u, hu⟩ := v748001.w911925 (show X.map (U x - x') = 0 by
      rw [map_sub, ← (hU x ha).1, h, sub_self])
      ((w591505 (hU y hb).1 _).2 hb)
    obtain ⟨v, w573381⟩ := v748001.w911925 ((w591505 h _).2 ha)
      (show X.map (U y - y') = 0 by rw [map_sub, ← (hU y hb).1, h', sub_self])
    rw [map_nsmul, map_nsmul, ← add_sub_cancel x' (U x), smul_add, w626434] at e
    nth_rewrite 1 [← add_sub_cancel y' (U y)] at e
    simp only [smul_add, w685715, w941737,
      w537319] at e hu w573381 ⊢
    refine ((congrArg (fun t => σ.1 (w244397 t)) (by
      push_cast; ring)).trans e).trans (w205253 (4 * (u + v)) ?_)
    rw [Int.cast_mul, Int.cast_add, ← Complex.ofReal_intCast u, ← Complex.ofReal_intCast v, ← hu,
      ← w573381]
    push_cast
    ring
  · have : NeZero (16 * k) := ⟨mul_ne_zero (by norm_num) X.ne_zero⟩
    obtain ⟨F, hF, c⟩ := X.w848908 σ 0
    refine ⟨16, by
      norm_num, _, fun z => ?_, _, X.w211539 (w415959 0), X.w211539 hF, fun a =>
        ?_⟩
    · obtain ⟨b, hb⟩ :=
        Function.ne_iff.1 (X.w499241.w023966 (m := 2) (by decide) (by decide) 0)
      have e : w680086 (0 : v892385 (Fin g) (16 * k)) = 0 := by
        ext <;> simp [w680086]
      have := congrFun z (((16 : ℕ) : ℝ)⁻¹ • w680086 b)
      rw [w067903 (by norm_num), v414582, e, ite_eq_left (show w101243 _ _ from fun l _ =>
        ⟨0, by
        simp [w040172]⟩),
        w886934] at this
      exact hb (by simp [w456002, w360844, this])
    obtain ⟨N, N₀, ha, -⟩ := order a a
    refine ⟨N, N₀, fun a' h => ?_⟩
    simpa only [mul_smul, w067903 N₀] using c N _ _ N₀ (by
      rwa [sq, mul_smul, w067903 N₀]) (w727026 h)

noncomputable def v563462 {t : ℕ} (t₀ : t ≠ 0) : v748001 g (t * k) C Γ where
  Ω := X.Ω
  map := X.map.comp (DistribSMul.toAddMonoidHom _ (t : ℝ)⁻¹)
  action := X.action
  w499241 := X.w499241
  ne_zero := mul_ne_zero t₀ X.ne_zero
  surjective := X.surjective.comp fun a => ⟨t • a, (smul_comm _ _ _).trans (w067903 t₀ a)⟩
  integral a h :=
    X.integral a (by
      rw [← w067903 t₀ a, map_nsmul]; exact (congrArg _ h).trans (smul_zero _))
  exponent l := (congrArg X.map (by
    rw [mul_smul]
    exact (smul_comm _ _ _).trans (w067903 t₀ _))).trans (X.exponent l)
  conjugate σ := by
    have up {a} (h : X.map ((t : ℝ)⁻¹ • a) = 0) : X.map a = 0 := by
      rw [← w067903 t₀ a, map_nsmul, h, smul_zero]
    obtain ⟨F, h₁, h₂, h₃⟩ := X.conjugate σ
    exact ⟨F, h₁, fun l h => h₂ l (up h), fun n n₀ => (h₃ n n₀).imp fun U =>
      Exists.imp fun d h a ha =>
      ⟨(h _ ((congrArg _ (smul_comm _ _ _)).trans ha)).1.trans (congrArg _ (map_smul U _ a)),
        (h a (up ha)).2.1,
        fun b hb => (h a (up ha)).2.2 b (up hb)⟩⟩

variable {X} {Y : w544855 g k Γ} {t : ℕ} (t₀ : t ≠ 0) (h : X.w408901 Y)
include h

theorem w408901.w397249 {F : w340506 (Fin g) → ℂ} :
    w463289 Y.Ω Y.lattice ((16 * t) ^ 2)
    (fun a => F (((16 * t : ℕ) : ℝ) • a)) ↔ (X.v563462 t₀).v907411 F := by
  have s₀ : ((16 * t : ℕ) : ℝ) ≠ 0 := by positivity
  have key (l a) : w360844 ((16 * t) ^ 2 : ℕ) l (fun a => F (((16 * t : ℕ) : ℝ) • a)) a =
      w360844 1 (16 • t • l) F (((16 * t : ℕ) : ℝ) • a) := by
    rw [w360844, w360844, smul_add, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℝ,
      w478646, w844390]
    congr 2
    push_cast
    ring
  rw [w463289, h.period]
  refine and_congr ⟨fun k => ?_, fun k => by simpa using w040034 (Ω := X.Ω) k ((16 * t : ℕ) : ℝ)⟩
    ⟨fun k l hl => funext fun a => ?_, fun k l hl => funext fun a => (key _ _).trans (congrFun (k _
      ((congrArg X.map ((smul_comm _ _ _).trans (w067903 t₀ _))).trans ((h.mem_iff l).1 hl)))
        _)⟩
  · have := w040034 k ((16 * t : ℕ) : ℝ)⁻¹
    rwa [Nat.cast_pow, ← mul_pow, inv_mul_cancel₀ s₀, one_pow, funext fun a =>
      congrArg F (smul_inv_smul₀ s₀ a)] at this
  obtain ⟨b, hb⟩ := X.w840024 one_ne_zero ((congrArg _ (one_smul _ _)).trans hl)
  replace hb : w940000 b = (t : ℝ)⁻¹ • l := hb
  rw [← smul_inv_smul₀ s₀ a, ← w067903 t₀ l, ← hb, ← key, k b ((h.mem_iff b).2 (hb ▸ hl))]

theorem w408901.w175774 {ι : Type} {ψ : ι → w340506 (Fin g) → ℂ}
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
    have value {a : w340506 (Fin g)} {x} (hx : w940000 x = (t : ℝ)⁻¹ • a) :
        ((16 * t : ℕ) : ℝ)⁻¹ • (16 * n) • a = w940000 (n • x) := by
      rw [w882731, hx, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
    have mem : n • n • x ∈ Y.lattice := by
      rw [h.mem_iff, ← mul_smul, ← sq, w882731, hx, Nat.cast_smul_eq_nsmul, smul_comm]
      exact ha
    have move : w492574 (Y.action σ) n (n • x) (n • x') := by
      rw [w492574, smul_comm, smul_comm _ n, w246012 n₀, w246012 n₀, h.w751708, hx,
        hx']
      exact e
    obtain ⟨y, hy⟩ := Y.w292467 σ (mul_ne_zero two_ne_zero n₀) (n • x)
    obtain ⟨l, hl, rfl⟩ := move.v305604 (hy.mono (by omega) (dvd_mul_left n 2)) n₀
    obtain ⟨z, hz⟩ := Y.w334296 hl (move.v891801 n₀ mem)
    beta_reduce
    rw [value hx, value hx', w544855.w134051 (form i) (fixed σ i) n₀ mem hy,
      ← congrFun ((form i).2 _ (nsmul_mem hl n)) (w940000 (n • x')), w360844, w519803,
        w397331, w545593, ← w436927, hz,
      w205253 (t := 0) (128 * t ^ 2 * z) (by push_cast; ring), w922061, one_mul]
  have := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ ℂ fun a => ((16 * t : ℕ) : ℝ)⁻¹ • a)
    (w223354 _ ((h.w397249 t₀).2 (w415959 b)))
  rw [Submodule.map_span, ← Set.range_comp] at this
  exact (funext fun a => congrArg _ (smul_inv_smul₀ s₀ a) : _ = (X.v563462 t₀).v414582 b) ▸ this

end w595962.v748001

end

section

open w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699
namespace w595962

open CategoryTheory AlgebraicGeometry Matrix

variable {K : w158202} [NumberField K] {A : w440208 K} {e : w687479 →+* ℂ} {g k : ℕ}
    {ι : Type} {F : w683817 A e g}
  {X : v748001 g k (w511088 A (e.comp (algebraMap K w687479))) (w523151 (e '' K))}

theorem w683817.v372544.w877427 (cover : F.v372544 X) {σ : w523151 (e '' K)}
    {s : w115993 K}
    (hs : ∀ z, σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0) (h : ∀ P : w620177 A, n • P = 0 →
      s • P = P) {y}
    (hy : n • y = 0) : X.action σ y = y := by
  obtain ⟨P, rfl⟩ : ∃ P, w511088.w560990 A e rfl P = y :=
    w653375 (A := w552837.w209709 A)
      (w358375 w600479) rfl n₀ hy
  refine w511088.ext ?_
  conv_rhs => rw [← h P (w973172 (w552837.w209709 A) e rfl
    ((map_nsmul (w511088.w560990 A e rfl) n P).trans
      (hy.trans (map_zero (w511088.w560990 A e rfl)).symm)))]
  rw [cover.2]
  change w134788 (σ.1 : ℂ →+* ℂ) ≫ w134788 e ≫ P.v036027 = w134788 e ≫ w134788
    (s.1 : w687479 →+* w687479) ≫ P.v036027
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (w134788 · ≫ P.v036027) (RingHom.ext hs)

theorem w683817.v372544.w701717 [Fintype ι] (cover : F.v372544 X) {ψ : ι →
    w340506 (Fin g) → ℂ}
    (s : X.w528823 ψ) :
      ∃ (B : w440208 K) (c : w874488 B.X ι) (u : w340506 (Fin g) →+ w511088 B
      (e.comp (algebraMap K w687479))),
      w926949 A B ∧ Function.Surjective u ∧ ∀ a,
        c.w375031 (u a).v036027 (ψ · (16 • a)) := by
  obtain ⟨f, Λ, h⟩ := s.w039242
  have w363672 (i) (n : ℕ) (x) (n₀ : n ≠ 0) (hx : X.map (n • x) = 0) : IsAlgebraic ℚ (ψ i x) := by
    obtain ⟨m, y, hy⟩ :=
      w618520 1 e.fieldRange (x := ψ i x) fun σ hσ => ((s.w192247
      ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ _ ⟨z, rfl⟩⟩ i).w293580 n₀ (fun y =>
        cover.w877427 (s := 1)
        (fun z => hσ _ ⟨z, rfl⟩) (by positivity) fun P _ => one_smul _ P) hx).symm
    rw [one_pow, pow_one] at hy
    exact hy ▸ ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).algHom e.toRatAlgHom
  have tor := h.tor (e := e) w363672
  obtain ⟨B, c, u, hu⟩ := tor.w701717 K fun σ hσ =>
    h.w998937 s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : w752377 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.w298663 tor).trans (by simp)
  obtain ⟨F'⟩ := ((w700985 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.w740060 tor (w := F'.exp) ⟨F'.w930496.1, F'.w930496.2, F'.w930496.3, F'.w930496.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.w499241.w643088
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (w635763 X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.w255389, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    u.comp P.toLinearEquiv.toAddMonoidHom,
      w842965.w563291 F F' (L.symm.trans T.symm.toLinearEquiv) (fun z => ?_)
      fun γ Q Q' z w fin hQ hQ' hw => ?_, hu.surj.comp P.surjective, fun a => ?_⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := w723346 e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.w489535 (g := γ) hσ (hQ'.trans ha') _).2 (h.v251235 s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (w511088.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change w134788 (σ : ℂ →+* ℂ) ≫ w134788 e ≫ Q.v036027 = w134788 e ≫ w134788
      (γ.1 : w687479 →+* w687479) ≫ Q.v036027
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (w134788 · ≫ Q.v036027) (RingHom.ext hσ)
  obtain ⟨d, d₀, hd⟩ := h.value a
  rw [← hP, ← inv_smul_eq_iff₀ d₀] at hd
  exact (hu.co (P a)).w690989.2 ⟨Units.mk0 _ (inv_ne_zero d₀), hd.symm⟩

theorem w596424 : w254040 := fun K _ A e => by
  obtain ⟨F, k, X, cover⟩ := w121812 A e
  obtain ⟨Y, law⟩ := X.w361651
  have fix {σ : w523151 (e '' K)} {s : w115993 K} (hs : ∀ z,
    σ.1 (e z) = e (s.1 z)) {n : ℕ} (n₀ : n ≠ 0)
      (h : ∀ P : w620177 A, n • P = 0 → s • P = P) (y) (hy : n • y = 0) :
        Y.action σ y = y := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine (law.w751708 σ a a).2 (cover.w877427 hs n₀ h ?_)
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← w882731, ← law.mem_iff]
    exact (QuotientAddGroup.eq_zero_iff _).1 hy
  refine ⟨k, Y, fun n n₀ =>
    (w309365 (w693972 w600479
      (w552837.w209709 A) n₀)).imp fun S hS σ hσ => ?_,
    fun w E r hr ne good σ s hs frob j => ?_, ?_⟩
  · obtain ⟨s, hs⟩ := w220579 e (K := K) fun z hz => σ.2 _ ⟨z, hz, rfl⟩
    exact fix (s := s) hs n₀ (hS s fun z hz => e.injective ((hs z).symm.trans (hσ z hz)))
  · let γ : w115993 K :=
      ⟨s, fun z hz => e.injective ((hs z).symm.trans (σ.2 _ ⟨z, hz, rfl⟩))⟩
    exact fix (s := γ) hs (pow_ne_zero j hr.ne_zero) fun P => good γ ⟨E, frob⟩ _ P fun d => ne
      ((Nat.prime_dvd_prime_iff_eq E.prime.out hr).1 (E.prime.out.dvd_of_dvd_pow
        (Int.natCast_dvd_natCast.1
        ((w922753.w522751 ⟨E.p, E.e, E.above⟩ _).1 d)))).symm
  rintro _ m ψ s₀ ⟨t, rfl⟩ form w223354 fixed
  have t₀ := right_ne_zero_of_mul s₀
  have t₁ : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.2 t₀
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨B, c, u, iso, w069986, co⟩ :=
    w683817.v372544.w701717 (F := F) (X := X.v563462 t₀)
    ⟨⟨(t : ℂ)⁻¹ • N, by simp [N₀, t₀], fun a => (hN ((t : ℝ)⁻¹ • a)).trans (by
      rw [w731808, mulVec_smul, smul_mulVec, Complex.ofReal_inv, Complex.ofReal_natCast]
      rfl)⟩, act⟩ (law.w175774 t₀ form w223354 fixed)
  refine ⟨B, c, u.comp (nsmulAddMonoidHom t), iso, w069986.comp fun a => ⟨_, w067903 t₀ a⟩,
    fun a => ?_⟩
  change c.w375031 (u (t • a)).v036027 _
  simpa only [← mul_smul 16 t, smul_comm _ (16 * t), w067903 s₀] using co (t • a)

end w595962

end
