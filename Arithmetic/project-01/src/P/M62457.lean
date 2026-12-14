import P.M47078
import P.M42869
import P.M52004

namespace w595962

open w242173.K w242173.K.w561525 w123946 Matrix

def w673267 {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S, (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : V (Fin g) → ℂ}

theorem w884518.v563462 (h : w884518 N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    w884518 (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.w499379
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, w371225, Prod.smul_fst, w024670, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [v159054, smul_add, w370283, w542873, smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem w884518.w309347 (h : w421579 Ω) (hF : w884518 N Ω q F) (hG : w884518 N Ω q G) (x : V (Fin g)) :
    w884518 N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : w750543 Ω q F) : w884518 0 Ω q F := ⟨hF, fun l => funext fun a => by simp [v159054, sym, ex]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.w499379.v159054 h x)).mul (zero (hG.w499379.v159054 h (-x)))).w499379 using 2 with a
    simp only [Pi.mul_apply, v159054, add_comm a]
    rw [mul_mul_mul_comm, ← w958366, w985354]
    simp [w287139]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [v159054, add_assoc]
    rw [mul_mul_mul_comm, ← w958366, w668331, w668331, w129431 _ (-x), w985354, w129431 x]
    push_cast
    congr 2
    ring

theorem w884518.w836453 (h : w421579 Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : w884518 N Ω 1 F) (x y : V (Fin g)) :
    ∃ u : V (Fin g) → ℂ, u y ≠ 0 ∧ w884518 (2 * N) Ω 1 fun a => F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (w971493 h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (w971493 h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => v779970 N Ω (-x + (2 : ℝ)⁻¹ • a) b * v779970 N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using w884518.v563462 (r := 2)
    ((hF.w309347 h (w727009 h hN b) x).mul ((w727009 h hN c).pow 2)) two_ne_zero

def w313896 : w811617 (Fin g) →ₗ[ℚ] V (Fin g) where
  toFun := v382633
  map_add' a b := by ext <;> simp [v382633]
  map_smul' t a := by ext <;> simp [v382633, Rat.smul_def]

theorem w175901 {e : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l, IsRat (e (w502884 l))) :
    ∃ p : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g), ∀ a, v382633 (p a) = e (v382633 a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ w313896) a ∈ LinearMap.range w313896 := by
    obtain ⟨m, m₀, hm⟩ := w663529.w876982 a
    obtain ⟨l, hl⟩ := w663529.w495393.1 hm
    obtain ⟨b, hb⟩ := w663529.w831424 (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul, Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective w313896 w663529.w055114).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := w313896) (h := w663529.w055114) _⟩

variable {L : AddSubgroup (w811617 (Fin g))}

theorem w463289.v651468 (h : w463289 Ω L q F) : w463289 Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · simp only [f₂, w212936, Prod.fst_neg, w972734, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _, show v382633 (-l) = -v382633 l from map_neg w313896 l]
    simp only [v159054, neg_add, w985354, w129431 _ (-a), ← w129431]

namespace w544855

variable {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ} {a a' : w811617 (Fin g)}

theorem w862436 (h' : w463289 X.Ω X.lattice q F') (c : w276763 σ.1 (X.action σ) F F')
    (e : X.action σ a = a') : F' (v382633 a') = 0 ↔ F (v382633 a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.w292467 σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [w492574, e, eq_comm] using w492574.v873494 n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (v382633 b), v159054, mul_eq_zero, or_iff_right (w714227 _),
    ← show v382633 _ = v382633 _ + v382633 _ from map_add w313896 _ _, add_neg_cancel_left]

variable (X) in
def w988562 : AddSubgroup (w811617 (Fin g)) where
  carrier := {a | (a : w811617 (Fin g) ⧸ X.lattice) ∈ X.v144756}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def w201531 : AddSubgroup (w811617 (Fin g)) :=
  w673267 (S := (· ∘ v382633) '' {F | w463289 X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.v651468, funext fun a => e ▸ congrArg F (map_neg w313896 a).symm⟩) X.w988562

variable (X q) in
noncomputable def w671784 : AddSubgroup (V (Fin g)) :=
  w673267 (S := {F | w463289 X.Ω X.lattice q F}) (fun _ h => h.v651468)
    ((X.w201531 q).map w313896.toAddMonoidHom)

theorem w243562 : v382633 a ∈ X.w671784 q ↔ a ∈ X.w201531 q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add w313896 x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add w313896 x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem w959343 (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.w201531 (r ^ 2)) (e : X.action σ a = a') :
    a' ∈ X.w201531 (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.w917216 r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : w811617 (Fin g)} (e : X.action σ⁻¹ b' = b) := w862436 (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' := x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem v262091 (h : w463289 X.Ω X.lattice q F) : w884518 k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := w663529.w831424 (w103710 l)
  have e := h.2 _ (X.exponent a (w663529.w495393.2 ⟨l, ha⟩))
  rwa [show v382633 (k • a) = k • v382633 a from map_nsmul w313896 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end w544855

theorem w477800 (cut : w900959) : w470843 := by
  refine ⟨fun t => w100696 t (2 * (t * t)) ^ 2, by unfold w100696; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.w671784 (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.w671784 (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.w671784 (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := cut g (2 * (r * k)) X.Ω H {G | w884518 _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.w499241
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.v262091 hF).v563462 r₀).w836453 X.w499241 (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show w100696 g (2 * (r * k)) ^ 2 ≤
      w100696 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold w100696
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (w100696 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (w100696 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.w988562) : a ∈ X.w201531 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.w201531 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.w201531 (r ^ 2)) : ∃ l, (c : ℝ) • (v382633 a - e (v382633 a)) = (k : ℝ) • w502884 l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.w243562.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, w586524, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := w175901 (e := e) fun l => by
    obtain ⟨a, ha⟩ := w663529.w831424 (w103710 l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (w663529.w495393.2 ⟨l, ha⟩)))
    rw [show v382633 (k • a) = k • v382633 a from map_nsmul w313896 k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [w240570, w586524, w586524, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.w201531 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := w663529.w831424 (w103710 l)
    convert X.exponent b (w663529.w495393.2 ⟨l, hb⟩) using 1
    refine w663529.w055114 ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul w313896 c _).trans (((congrArg _ (map_sub w313896 _ _)).trans hl).trans
      (map_nsmul w313896 k b).symm)
  replace range (a) : p a ∈ X.w201531 (r ^ 2) := by
    rw [← X.w243562, ← mem, hp, ← map_smul]
    exact range _
  have w591926 (a b : w811617 (Fin g)) : sym (v382633 a) (v382633 b) = w419095 a b := by simp [sym, w419095, v382633, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => w663529.w055114 ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← w591926, ← w591926, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => w416337 X.w499241 hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.w959343 r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end w595962
