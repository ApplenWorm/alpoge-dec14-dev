import P.M56452

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w164232
open Matrix w581521.w397618 w581521.w397618.w534253 w581521.v169275
open w933418 (v921748 w940399 Eqv w932892 w277309 v083616 v159054 v836415 w015331 w524132 w605271)
open w234091 (w608540 w825642)
open w380013.K (w991203 w518282 w840396 w991288 w138600 w089934 w257436 w912113)
variable {D : w063846} {d M N p j r : ℕ} {α β : w427199 D.n ℚ} {γ : w473129 D.n} {v : v921748 p}
  {T : w534253} {o : w057085 T D} {m : T.w558391} {C : D.v410370} {g η : T.G} {A : Subgroup T.G}

theorem w274327 (h : w940399 D D d α) : ∃ A, w210557 A = (d : ℚ) • α := (w991203.1 h).2.2.2.2.1
theorem w180479 (h : w851664 D r N α) (h' : w851664 D r N β) : w851664 D r N (α * β) := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨⟨j', b⟩, k', B, e'⟩ := h'
  obtain ⟨Z, z⟩ := w274327 a
  refine ⟨⟨j + j', pow_add r j j' ▸ w138600 a b⟩, k + k' + j, r ^ k • (Z * B) + r ^ (k' + j) • A, ?_⟩
  change _ = (N : ℚ) • w210557 _ at e e' ⊢
  rw [map_add, map_nsmul, map_nsmul, map_mul, smul_add, smul_comm (N : ℚ), smul_comm (N : ℚ), ← mul_smul_comm, ← e, ← e', z]
  simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one]
  module
theorem w784421 (h : w851664 D r N α) : w851664 D r N α⁻¹ := by
  obtain ⟨⟨j, a⟩, k, A, e⟩ := h
  obtain ⟨Z, z⟩ := w274327 (w991288 a)
  refine ⟨⟨j, w991288 a⟩, k + j, -(Z * A), ?_⟩
  change _ = (N : ℚ) • w210557 _ at e ⊢
  rw [map_neg, map_mul, smul_neg, ← mul_smul_comm, ← e, z]
  simp only [Nat.cast_pow, smul_mul_assoc, mul_smul_comm, mul_sub, mul_one, w840396 a]
  module
theorem w814093 : w851664 D r N 1 := ⟨⟨0, w089934 (pow_zero r ▸ one_pos)⟩, 0, 0, by simp⟩
theorem w929310 (h : w940399 D D d α) (x : w295602 D.n ℚ) : α⁻¹ *ᵥ α *ᵥ x = x := by rw [mulVec_mulVec, w840396 h, one_mulVec]
theorem w779923 (o : w057085 T D) (P : w427199 D.n ℚ → Prop) (a : P 1) (b : ∀ α β, P α → P β → P (α * β)) (c : ∀ α, P α → P α⁻¹) : ∃ Δ, w265480 o P Δ :=
  ⟨⟨⟨⟨{g | P (o.mat g)}, fun h k => (congrArg P (map_mul o.mat _ _)).mpr (b _ _ h k)⟩, (congrArg P (map_one o.mat)).mpr a⟩,
    fun h => (congrArg P (w468747 o.mat _)).mpr (c _ h)⟩, fun _ => Iff.rfl⟩
theorem w288126 (p0 : p ≠ 0) (h : w940399 D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ v024928 o (w589827 v D (M * d ^ 2) j)) :
    η⁻¹ * g * η ∈ v024928 o (w589827 v D M j) := by
  obtain ⟨δ, u, e⟩ := a
  exact (w868543 p0 h c u).imp fun γ w => ⟨w.1, by rw [map_mul, map_mul, w468747, e, w.2]⟩
theorem w243659 (p0 : p ≠ 0) (h : w940399 D D d (o.mat η)) (c : d.Coprime p) (a : g ∈ v024928 o (w589827 v D (M * d ^ 2) j)) :
    η * g * η⁻¹ ∈ v024928 o (w589827 v D M j) := by
  simpa only [inv_inv] using w288126 (η := η⁻¹) p0 (w468747 o.mat η ▸ w991288 h) c a
theorem w419217 (is : Is o 1 C M m) (M0 : 0 < M) (hp : p.Prime) (c : N.Coprime p) : v080436 m (v024928 o (w589827 v D (M * N) j)) :=
  ⟨(o.op _).2 ⟨_, Nat.mul_pos (Nat.mul_pos M0 (Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using c))) (pow_pos hp.pos j),
    fun _ γ a e => ⟨γ, w668241 a, e⟩⟩, fun _ ⟨γ, a, e⟩ => (w868153 is).2 ⟨γ, w912113 (Dvd.intro _ rfl) a.1, e⟩,
    ⟨fun n a g => let ⟨_, b, e⟩ := (w868153 is).1 g.2
      w243659 (η := g.1) (g := n.1) hp.ne_zero (e ▸ w361182 b) (Nat.coprime_one_left p) (by rwa [one_pow, mul_one])⟩⟩
theorem w004546 (C : D.v410370) (h : γ ∈ D.w499190 3) {a : w295602 D.n ℚ} (k : ∀ y ∈ D.X, w234091.w776185 D y a) : w858857 γ *ᵥ a = a := by
  obtain ⟨d, d0, A, e⟩ := w810138.w047994.w004446 a
  replace e : w684624 A = (d : ℚ) • a := funext fun i => (e i).symm
  have w := (C.wf _ _ _ (fun _ => γ.1) ((C.one _ (mem_connectedComponentIn D.mem) _ _).2 ⟨γ, h, rfl, fun _ _ => w608540⟩)).2.2.2.2
  have : γ.1 *ᵥ A = A := funext fun i => sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((w (((γ.1 *ᵥ A - A) i).natAbs + 1) (Nat.succ_pos _) A).2 (fun x u => by
      rw [show w729349 (w684624 A) = (d : ℝ) • w729349 a from funext fun i => by simp [e, w729349], mulVec_smul, k x u, smul_zero]) i)
    (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _))
  have := congrArg w684624 this
  rw [w234091.w680328, e, mulVec_smul] at this
  exact smul_right_injective _ (Nat.cast_ne_zero.2 d0.ne') this
theorem w034366 (w072722 : w909851) {c : w295602 D.n ℝ} {𝔱 : w508236 D.n} (b : w524132 D c 𝔱) : w119390 fun _ v => ∀ δ, w568236 v c 𝔱 δ → w847486 v.V δ ∧ w847486 v.V δ⁻¹ := by
  obtain ⟨-, -, e, al, he⟩ := w072722 D c 𝔱 b
  let E : w427199 D.n w340002 := of fun i j => ⟨e i j, mem_algebraicClosure_iff.2 (al i j)⟩
  have d0 : E.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := of e)).1
    e.linearIndependent)).ne_zero (((algebraMap w340002 ℂ).map_det E).symm.trans (by rw [z, map_zero]))
  have F : E⁻¹.map (algebraMap w340002 ℂ) * of e = 1 := (Matrix.map_mul (f := algebraMap w340002 ℂ) (L := E⁻¹) (M := E)).symm.trans (by
    rw [nonsing_inv_mul _ d0.isUnit]; exact Matrix.map_one _ (map_zero _) (map_one _))
  have hc : Complex.I • v337716 c ∈ v015092 𝔱 := Submodule.smul_mem _ _
    (L.w101330.2 fun φ => L.w990276.1 b.1.2.2 (φ ∘ₗ Complex.ofRealHom.toAddMonoidHom.toRatLinearMap))
  choose μ hμ using fun k => (he k).1 _ hc
  refine w770691 (w283471 (w858985 fun q : _ × _ => w152416 (al q.1 q.2))
    (w858985 fun q : _ × _ => w152416 (mem_algebraicClosure_iff.1 (E⁻¹ q.1 q.2).2))) fun p V _ lt ⟨v1, v2⟩ _ δ ⟨⟨i, hk⟩, fx, _, ty⟩ => ?_
  choose l hl using fun k => (he k).2 (w626589 δ) (w302944 hk.2.1.1) ((Submodule.span_le (p := LinearMap.eqLocus (w626589 δ).mulVecLin .id)).2 (by
    rintro _ ⟨x, u, rfl⟩; exact (w827376 δ x).symm.trans (by rw [fx x u]; rfl)))
  have u : ∀ k, μ k = 0 → V.valuation (l k) = 1 := fun k z => by
    simpa using ty (e k) 0 (l k) (e.ne_zero k) (by rw [hμ, z, Int.cast_zero]) (hl k)
  have key : ∀ β : w427199 D.n ℚ, (∀ k, μ k = 0 → ∃ l ∈ V, w626589 β *ᵥ e k = l • e k) → w847486 V β := fun β h x w790841 w484959 i => by
    obtain ⟨a, w691979, rfl⟩ : ∃ a : w295602 D.n ℂ, (∀ k, a k ∈ V) ∧ x = ∑ k, a k • e k := ⟨x ᵥ* E⁻¹.map (algebraMap w340002 ℂ),
      fun k => V.toSubring.sum_mem (t := .univ) fun t _ => V.mul_mem _ _ (w790841 t) (v2 (t, k)), (vecMul_one x).symm.trans (by
        rw [← F, ← vecMul_vecMul, vecMul_eq_sum]; rfl)⟩
    have z : ad D.L ℂ (Complex.I • v337716 c) *ᵥ ∑ k, a k • e k = 0 := by
      rw [L.w758509, smul_mulVec]; exact (congrArg _ (w484959 c b.1.1)).trans (smul_zero _)
    simp only [mulVec_sum, mulVec_smul, hμ, smul_smul] at z
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_mem fun k _ => ?_
    obtain z | z := mul_eq_zero.1 (Fintype.linearIndependent_iff.1 e.linearIndependent _ z k)
    · simp [z]
    · obtain ⟨l, lv, w⟩ := h k z
      rw [mulVec_smul, w]; exact mul_mem (w691979 k) (mul_mem lv (v1 (k, i)))
  refine ⟨key _ fun k z => ⟨_, (V.valuation_le_one_iff _).1 (u k z).le, hl k⟩, key _ fun k z =>
    ⟨(l k)⁻¹, (V.valuation_le_one_iff _).1 (by rw [map_inv₀, u k z, inv_one]), ?_⟩⟩
  rw [eq_inv_smul_iff₀ (fun w => by simpa [w] using u k z), ← mulVec_smul, ← hl, w951635 (w840396 hk)]

theorem w176918 (w072722 : w909851) (w785716 : w908667) : w256755 := fun D C M T o m M0 w654583 is => by
  refine ⟨fun r N U => ?_, w770691 (w336578 D.n M0) fun p V hp _ al lt N j c => ⟨v024928 o (w589827 ⟨V, lt⟩ D (M * N) j), fun _ => Iff.rfl,
    w419217 is M0 hp c, ?_, fun d η A' cd h l g a => w243659 hp.ne_zero h cd ((l g).1 a)⟩, fun c 𝔱 b =>
      w770691 (w283471 (w034366 w072722 b) (w401398 M0)) fun p V hp _ ⟨w492569, w335936⟩ lt N j A δ cN l ty g hg fx => ?_⟩
  · obtain ⟨Δ, a⟩ := w779923 o (w851664 D r N) w814093 (fun _ _ => w180479) fun _ => w784421
    refine (w779923 o (w570568 r N U) ⟨w814093, by simp, by simp⟩ (fun α β h k => ⟨w180479 h.1 k.1, fun x u => ?_, fun x u => ?_⟩)
      fun α h => ⟨w784421 h.1, fun x u => ?_, fun x u => ?_⟩).elim fun Δ' b => ⟨Δ, Δ', a, b⟩
    · rw [← mulVec_mulVec]; exact h.2.1 _ (k.2.1 x u)
    · rw [← mulVec_mulVec, k.2.2 x u, h.2.2 x u]
    · obtain ⟨_, k⟩ := h.1.1
      obtain ⟨z, e⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (α.mulVecLin.restrict h.2.1) from fun a b e =>
        Subtype.ext ((w929310 k _).symm.trans ((congrArg (α⁻¹ *ᵥ ·.1) e).trans (w929310 k _)))) ⟨x, u⟩
      rw [← show α *ᵥ z.1 = x from congrArg Subtype.val e, w929310 k]; exact z.2
    · exact (congrArg _ (h.2.2 x u).symm).trans (w929310 h.1.1.choose_spec x)
  · rintro rfl w466947 w269440
    have l := w419217 (v := ⟨V, lt⟩) (j := 0) is M0 hp c
    have := l.2.2
    have := Fact.mk hp
    have : Finite (m.Γ ⧸ (v024928 o (w589827 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) := Nat.finite_of_card_ne_zero (m.op.2 _ l.1)
    obtain ⟨s, w041592⟩ := exists_prime_orderOf_dvd_card' (G := m.Γ ⧸ (v024928 o (w589827 ⟨V, lt⟩ D (M * N) 0)).subgroupOf m.Γ) p w269440
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    obtain ⟨γ, u, f⟩ := (w868153 is).1 g.2
    obtain ⟨e, e1, e2⟩ := v121985 hp (w722621 al w466947) (A := γ.1) (B := γ⁻¹.1) (γ.mul_inv ▸ w608540)
    exact e1 (w041592 ▸ orderOf_dvd_of_pow_eq_one ((QuotientGroup.eq_one_iff (g ^ e)).2 ⟨γ ^ e,
      w668241 (w784756 (pow_mem u e) (by rwa [pow_zero, mul_one])), (map_pow o.mat g.1 e).trans (by rw [f, map_pow])⟩))
  obtain rfl : A = v024928 o (w589827 ⟨V, lt⟩ D (M * N) j) := Subgroup.ext l
  have w053395 := w419217 (v := ⟨V, lt⟩) (j := j) is M0 hp cN
  obtain ⟨γ, hγ, e⟩ := (w868153 is).1 hg
  obtain ⟨i, hk⟩ := ty.1
  obtain ⟨d, hd⟩ := (o.inj.2 (o.mat (δ * g * δ⁻¹))).1 ⟨_, rfl⟩
  obtain ⟨κ, hκ, w⟩ := w785716 D d _ (v836415 ⟨V, lt⟩ D (M * N) j) hd (fun _ a => w912113 (w654583.mul_right N) a.1) (fun a k => by
    rw [map_mul, map_mul, w468747, e, ← mulVec_mulVec, ← mulVec_mulVec, w004546 C (w912113 w654583 hγ)
      (w854009.1 (w827376 _ a ▸ w393532 (w991288 hk) (w854009.2 k))), mulVec_mulVec, w518282 hk, one_mulVec]) fun y hy => by
    obtain ⟨x, rfl⟩ := o.im.1.ge hy
    obtain ⟨a, ⟨κ, u, w⟩, z⟩ := v709014 w053395.1 w053395.2.1 fx x
    exact ⟨κ, u, by rw [← o.eqv, z, w152863 w]⟩
  replace w : w210557 γ.1 = (o.mat δ)⁻¹ * w210557 κ.1 * o.mat δ := e.symm.trans (by
    rw [← show o.mat _ = w210557 κ.1 from w, ← w468747, ← map_mul, ← map_mul]; congr 1; group)
  refine ⟨γ, ⟨w784756 hγ fun a b => ?_, (show w277309 γ.1 = _ from w) ▸
    w280227 hp.ne_zero hk (w492569 lt _ ty).1 (w492569 lt _ ty).2 (w361182 hκ.1) hκ.2⟩, e⟩
  obtain ⟨Z, z⟩ := w274327 hk
  obtain ⟨Z', z'⟩ := w274327 (w991288 hk)
  have k : (p ^ i * p ^ i) • (γ.1 - 1) = Z' * (κ.1 - 1) * Z := w380013.K.w096662 (show w210557 _ = w210557 _ by
    rw [map_nsmul, map_mul, map_mul, map_sub, map_sub, map_one, w, z, z', smul_mul_assoc, smul_mul_smul_comm, mul_sub, sub_mul, mul_one,
      w840396 hk, ← Nat.cast_mul, Nat.cast_smul_eq_nsmul])
  refine (Nat.isCoprime_iff_coprime.2 ((w335936.mul_left cN).pow_right (i + i))).dvd_of_dvd_mul_left ?_
  rw [pow_add, ← nsmul_eq_mul, ← Matrix.smul_apply, k]
  simp only [mul_apply]
  exact Finset.dvd_sum fun s _ => (Finset.dvd_sum fun t _ => (w751940 hκ.1 t s).mul_left _).mul_right _

theorem w708764 {V : ValuationSubring ℂ} {f : T.R} (h : f ∈ m.B V A) : IsIntegral (m.A V ⊤) f :=
  (Subring.closure_le (t := (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ a => a.2) h
theorem w460962 (ta : w701186.w193571) (h2 : w701186.w785010) (w663136 : w158891) (w159904 : w363655) (w553964 : w256755) : w828008 := fun D C M T o m M0 w654583 is => by
  refine w770691 (w283471 (w159904 D C M T o m M0 w654583 is).2 (w553964 D C M T o m M0 w654583 is).2.1) fun p V _ _ ⟨w059037, w553964⟩ lt w583643 d cd al η h η' hη => ?_
  obtain ⟨G, pt, -⟩ := w059037 lt
  obtain ⟨k, hk⟩ : ∃ k, w940399 D D (d ^ k) (o.mat η') := by
    obtain ⟨Δ, hΔ⟩ := w779923 o (fun α => ∃ k, w940399 D D (d ^ k) α) ⟨0, w089934 (pow_pos h.1 0)⟩
      (fun _ _ ⟨a, u⟩ ⟨b, w⟩ => ⟨a + b, pow_add d a b ▸ w138600 u w⟩) fun _ => .imp fun _ => w991288
    exact (hΔ _).1 (Subgroup.zpowers_le.2 ((hΔ η).2 ⟨1, (pow_one d).symm ▸ h⟩) hη)
  have w292559 := cd.pow_left k
  obtain ⟨A₀, -, l₀, -, w718523⟩ := w553964 lt 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, l, w899098, -⟩ := w553964 lt _ 0 (w292559.pow_left 2)
  have w368920 := al.elim (fun a => ta T m V p G A l (w899098 rfl (w619242 (w619242 a k) 2))) fun a => a _ A (w292559.pow_left 2) iA
  have c₁ : ∀ a ∈ A, η' * a * η'⁻¹ ∈ m.Γ := fun a u => l₀.2.1 (w718523 _ η' A w292559 hk (by rwa [mul_one]) u)
  have c₂ : ∀ a ∈ A, η'⁻¹ * a * η' ∈ m.Γ := fun a u => by
    simpa using l₀.2.1 (w718523 _ η'⁻¹ A w292559 (w468747 o.mat η' ▸ w991288 hk) (by rwa [mul_one]) u)
  have iso := h2 T m m V p η' A A o.can.1 G G l.2.1 l.2.1 w368920 w368920 c₁ c₂ fun x => by
    rw [← pt, ← pt]
    refine ⟨fun a => o.eqv η' x ▸ w583643 _ _ _ hk a, fun a => ?_⟩
    have := w583643 _ _ _ (w991288 hk) a
    rwa [← w468747, ← o.eqv, inv_smul_smul] at this
  refine ⟨iso, fun y I τ c i => (w663136 T m V p G A l.1 l.2.1 w368920).1 y I τ c _ (Subring.subset_closure ⟨fun a u => ?_, w708764
    ((iso.1 _).2 (Subring.subset_closure ⟨fun g a => w053239 m i g (bot_le (a := m.Γ) a),
      isIntegral_algebraMap (x := (⟨_, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩ : m.A V ⊤))⟩))⟩)⟩
  rw [← w735624, show a * η' = η' * (η'⁻¹ * a * η') by group, w735624, w053239 m i _ (c₂ a u)]
end w581521.w243304.w164232
