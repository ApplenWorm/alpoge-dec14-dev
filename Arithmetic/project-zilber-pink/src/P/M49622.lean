import P.M03304
import P.M25579
import P.M70619
import P.M17970

set_option autoImplicit false
noncomputable section
namespace w581521.w624951.E
open Matrix w581521.w063846 w581521.H w581521.w234091 w581521.Z.v080436
open w581521.L (w283727 w533388 w619373)

theorem v467982 {M P A : Type} [Monoid M] [Group P] [Finite P] [Monoid A] (π : M →* P) (ρ : M →* A) (k : ∀ u, π u = 1 → ρ u = 1) :
    ∃ (G : Subgroup P) (red : G →* A), (∀ g ∈ G, ∃ u, π u = g) ∧ ∀ u, ∃ g : G, g.1 = π u ∧ red g = ρ u := by
  obtain ⟨e, he⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.card_pos (α := P)).ne'
  have p : ∀ u, π (u ^ e) = (π u)⁻¹ := fun u => eq_inv_of_mul_eq_one_left (by rw [map_pow, ← pow_succ, ← he, pow_card_eq_one'])
  have w : ∀ u v, π u = π v → ρ u = ρ v := fun u v h => by
    rw [← mul_one (ρ u), ← k (u ^ e * v) (by rw [map_mul, p, h, inv_mul_cancel]), ← map_mul, ← mul_assoc, map_mul,
      k (u * u ^ e) (by rw [map_mul, p, mul_inv_cancel]), one_mul]
  let G : Subgroup P := ⟨MonoidHom.mrange π, fun ⟨u, h⟩ => ⟨u ^ e, h ▸ p u⟩⟩
  choose s hs using fun g : G => show ∃ u, π u = g from g.2
  exact ⟨G, ⟨⟨fun g => ρ (s g), k _ (hs 1)⟩, fun a b => (w _ _ (by rw [map_mul, hs, hs, hs]; rfl)).trans (map_mul ρ _ _)⟩,
    fun _ => id, fun u => ⟨⟨_, u, rfl⟩, rfl, w _ _ (hs _)⟩⟩

variable {D : w063846} {q N : ℕ} {α β α' β' : w427199 D.n ℚ} {w w' s s' v A B : w427199 D.n ℤ} {δ : w473129 D.n}
abbrev w517237 (n q : ℕ) : w427199 n ℤ →+* w427199 n (ZMod q) := (Int.castRingHom (ZMod q)).mapMatrix
variable (q) in
def w161820 (s : w427199 D.n ℤ) : Prop := w217210 3 s 1 ∧ IsUnit (w517237 _ q s)
variable (q) in
def w379601 (w : w427199 D.n ℤ) (α β : w427199 D.n ℚ) : Prop := ∃ s, w161820 q s ∧ β * w622489 _ w = w622489 _ s * α
theorem w161820.mul (h : w161820 q s) (h' : w161820 q s') : w161820 q (s * s') :=
  ⟨by simpa only [mul_one] using w587449 h.1 h'.1, map_mul (w517237 _ q) s s' ▸ h.2.mul h'.2⟩
theorem w908662 (h : δ ∈ D.w499190 3) : w161820 q δ.1 := ⟨w751940 h, δ.isUnit.map _⟩
theorem w073250 (h : IsUnit (w517237 _ q s)) : IsCoprime s.det q := ((ZMod.coe_int_isUnit_iff_isCoprime _ q).1
  ((Int.castRingHom (ZMod q)).map_det s ▸ (isUnit_iff_isUnit_det _).1 h :)).symm
theorem w379601.v122109 : w379601 q 1 α α := ⟨_, w908662 (one_mem _), by simp⟩
theorem w379601.mul (h : w379601 q w' β β') (h' : w379601 q w α β) : w379601 q (w' * w) α β' :=
  let ⟨_, a, e⟩ := h
  let ⟨_, b, f⟩ := h'
  ⟨_, a.mul b, by rw [map_mul, map_mul, ← mul_assoc, e, mul_assoc, f, mul_assoc]⟩
theorem w379601.left (h : w379601 q w α β) (a : δ ∈ D.w499190 3) : w379601 q w α (w430843 δ * β) :=
  one_mul w ▸ w379601.mul ⟨_, w908662 a, by rw [map_one, mul_one]; rfl⟩ h
theorem w136914 (h : w387423 D q α) : α⁻¹ * α = 1 := nonsing_inv_mul _ (w823828 h.1.1)

theorem w118672 (h : w387423 D q α) (h' : w387423 D q β) (a : w161820 q s) (b : w161820 q s')
    (e : β * α⁻¹ * w622489 _ s = w622489 _ s' ∨ w622489 _ s * (β * α⁻¹) = w622489 _ s') : ∃ δ ∈ D.w499190 3, β = w430843 δ * α := by
  obtain ⟨x, y, k⟩ := (w073250 a.2).mul_right (w073250 a.2)
  have i := mul_mem (w863114 h'.1.2) (w863114 h.2.1.2)
  have j : s.det • (β * α⁻¹) ∈ w935529 _ := e.elim (fun e => ⟨s' * s.adjugate, by
    rw [map_mul, ← e, mul_assoc _ (w622489 _ s), ← map_mul, mul_adjugate, map_zsmul, map_one, mul_smul_comm, mul_one]⟩)
    fun e => ⟨s.adjugate * s', by
      rw [map_mul, ← e, ← mul_assoc, ← map_mul, adjugate_mul, map_zsmul, map_one, smul_mul_assoc, one_mul]⟩
  rw [smul_mul_smul_comm, ← natCast_zsmul, Nat.cast_mul] at i
  obtain ⟨d, hd⟩ := add_mem (zsmul_mem j x) (zsmul_mem i y)
  rw [smul_smul, smul_smul, ← add_smul, k, one_smul] at hd
  rw [← hd, ← map_mul, ← map_mul] at e
  obtain ⟨S, c, f⟩ := w894007 (w917721 (A := d) (e.elim (fun e => w342742 e ▸ by
    simpa only [mul_one] using w587449 (w608540 (A := d)) (w125699 a.1)) fun e => w342742 e ▸ by
      simpa only [one_mul] using w587449 (w125699 a.1) (w608540 (A := d))) b.1)
  obtain ⟨δ, g, e⟩ := w728312 (w846888 h'.1.1 h.2.1.1) c (hd.symm.trans f)
  exact ⟨δ, g, by rw [e, mul_assoc, w136914 h, mul_one]⟩
theorem w379601.v206528 (r : w379601 q w α β) (r' : w379601 q w α' β) (h : w387423 D q α) (h' : w387423 D q α') : ∃ δ ∈ D.w499190 3, α' = w430843 δ * α :=
  let ⟨_, a, e⟩ := r
  let ⟨_, b, f⟩ := r'
  w118672 h h' b a (.inr (by rw [← mul_assoc, ← f, e, mul_assoc, mul_eq_one_comm.1 (w136914 h), mul_one]))
variable (q0 : 0 < q)
include q0
theorem lift (h : w387423 D q α) (a : w622489 _ A = q • α) (b : w622489 _ B = q • β) (g : w161820 q v) (c : w217210 (3 * q ^ 3) (B * w) (v * A)) :
    w379601 q w α β := by
  obtain ⟨_, ⟨t, rfl⟩, e⟩ := w670186.1 c
  obtain ⟨A', a'⟩ := w863114 h.2.1.2
  have k : w217210 (3 * q) (v + (3 * q) • (t * A')) v := w670186.2 ⟨_, ⟨t * A', rfl⟩, by rw [map_add, map_nsmul]⟩
  refine ⟨_, ⟨w917721 (w825642 (dvd_mul_right 3 q) k) g.1, (congrArg IsUnit (w014140.1 (w825642 (dvd_mul_left q 3) k))).mpr g.2⟩,
    w772506 q0 ?_⟩
  rw [← smul_mul_assoc, ← b, ← map_mul, e]
  simp only [map_mul, a, map_add, map_nsmul, a', add_mul, smul_add, mul_smul_comm, smul_mul_assoc, mul_assoc (w622489 _ t), w136914 h,
    mul_one, smul_smul]
  congr 2
  ring
theorem snd (r : w379601 q w α β) (r' : w379601 q w' α β') (c : w217210 (3 * q ^ 3) w w') (k : w387423 D q α) (h : w387423 D q β) (h' : w387423 D q β') :
    ∃ δ ∈ D.w499190 3, β' = w430843 δ * β := by
  obtain ⟨A, a⟩ := w863114 k.1.2
  obtain ⟨B, b⟩ := w863114 h'.1.2
  obtain ⟨s, g, e⟩ := r'
  have E : w622489 _ (B * w') = w622489 _ (s * A) := by rw [map_mul, map_mul, a, b, smul_mul_assoc, e, mul_smul_comm]
  obtain ⟨s', g', e'⟩ := lift q0 k a b g (w342742 E ▸ w587449 (w608540 (A := B)) c :)
  obtain ⟨s, g, e⟩ := r
  refine w118672 h h' g g' (.inl (((isUnit_iff_isUnit_det α).2 (w823828 k.1.1)).mul_right_cancel ?_))
  rw [mul_assoc, ← e, ← e', mul_assoc, ← mul_assoc β⁻¹, w136914 h, one_mul]
theorem v728609 {ι : Type} (f : ι → w427199 D.n ℤ) (h : ∀ a b, w217210 (3 * q ^ 3) (f a) (f b) → a = b) :
    Finite ι ∧ Nat.card ι ≤ (3 * q ^ 3) ^ D.n ^ 2 := by
  have : NeZero (3 * q ^ 3) := ⟨by positivity⟩
  have i : Function.Injective fun a => w517237 _ (3 * q ^ 3) (f a) := fun a b e => h a b (w014140.2 e)
  exact ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans_eq (by
    rw [w427199, Matrix, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two])⟩
theorem v302180 {𝒜 : Set (w427199 D.n ℚ)} (h : ∀ α ∈ 𝒜, w387423 D q α) : ∃ (k : ℕ) (a : Fin k → w427199 D.n ℚ), k ≤ (3 * q ^ 3) ^ D.n ^ 2 ∧
    (∀ ω, a ω ∈ 𝒜) ∧ (∀ ω ω', (∃ δ ∈ D.w499190 3, a ω' = w430843 δ * a ω) → ω = ω') ∧ ∀ β ∈ 𝒜, ∃ ω, ∃ δ ∈ D.w499190 3, a ω = w430843 δ * β := by
  let s : Setoid 𝒜 := ⟨fun α β => w379601 q 1 α.1 β.1, fun _ => .v122109, fun {α β} r =>
    let ⟨_, a, e⟩ := w379601.v206528 .v122109 r (h _ β.2) (h _ α.2); e ▸ w379601.v122109.left a, fun r r' => one_mul (1 : w427199 D.n ℤ) ▸ r'.mul r⟩
  choose A hA using fun α : 𝒜 => w863114 (h _ α.2).1.2
  obtain ⟨f, l⟩ := v728609 q0 (fun ω : Quotient s => A ω.out) fun a b c => Quotient.out_equiv_out.1
    (lift q0 (h _ a.out.2) (hA _) (hA _) (w908662 (one_mem _)) (by simpa using w125699 c))
  let e := (Finite.equivFin (Quotient s)).symm
  exact ⟨_, fun ω => (e ω).out.1, l, fun ω => (e ω).out.2, fun ω ω' ⟨_, a, k⟩ => e.injective (Quotient.out_equiv_out.1
    ((congrArg (w379601 q 1 _) k).mpr (w379601.v122109.left a))), fun β b => ⟨e.symm ⟦⟨β, b⟩⟧, w379601.v206528 .v122109 (by
      simp only [Equiv.apply_symm_apply]; exact Quotient.mk_out (s := s) ⟨β, b⟩) (h β b) (h _ (e _).out.2)⟩⟩
omit q0

theorem v282031 (w883369 : w792789) (c2 : F.w171972) : w865193 := fun D q q0 => by
  classical
  obtain ⟨k, a, a1, a2, -, w560602⟩ := v302180 q0 (𝒜 := {α | w387423 D q α}) fun _ => id
  obtain ⟨⟨U, -, u1, w780697⟩, -⟩ := w883369 D
  have m : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have e : D.v460018 U D.y₀ = D.X := Set.ext fun y => and_iff_left_of_imp fun h => sub_mem (w780697 y h).2.1 (w780697 _ m).2.1
  refine ⟨Finset.univ.image a, Finset.card_image_le.trans ((Finset.card_fin k).trans_le a1), Finset.forall_mem_image.2
    fun ω _ => a2 ω, fun α h => ⟨?_, fun γ g => ⟨⟨w846888 h.1.1 (w287438 g), w377220 q0 ?_⟩, ⟨w886663 (w846888 h.1.1 (w287438 g)),
      w377220 q0 ?_⟩, fun z k => ?_⟩⟩⟩
  · obtain ⟨ω, δ, b, e⟩ := w560602 α h
    exact ⟨_, Finset.mem_image_of_mem a (Finset.mem_univ ω), δ⁻¹, inv_mem b, by
      rw [e, ← mul_assoc, w430843, w430843, (w619373 δ).2, one_mul]⟩
  · exact smul_mul_assoc q α _ ▸ mul_mem (w863114 h.1.2) ⟨_, rfl⟩
  · rw [Matrix.mul_inv_rev, ← mul_smul_comm, inv_eq_right_inv (A := w430843 γ) (w619373 γ).1]
    exact mul_mem ⟨_, rfl⟩ (w863114 h.2.1.2)
  rw [← mulVec_mulVec, (c2 D U _ γ g (w780697 _ m).1 (e.symm ▸ (w380002.v905798 g).2)).2 z ((u1 z).2 k), h.2.2 z k]

theorem w783540 : w510712 := fun D C σ x x' u y y' v α β q m m' l i h => by
  obtain ⟨u', w, -⟩ := (v674970 D (w964141 C) σ x x' u m).1
  obtain ⟨v', w', -⟩ := (v674970 D (w964141 C) σ y y' v m').1
  rw [w394899 w.c w'.c] at l
  have z : ∀ {u v' : ℕ → w427199 D.n ℤ} {α β}, w966720 u → w966720 v' → v080706 u * w693447 α * v080706 v' = w693447 β → (∀ i j, (α i j).den ∣ q) →
      ∀ i j, (β i j).den ∣ q := fun {u v' α β} c c' e d => q.eq_zero_or_pos.elim (fun k _ _ => k ▸ dvd_zero _) fun q0 => by
    obtain ⟨A, a⟩ := w863114 d
    exact w377220 q0 ((w490111 ((c.mul (.const A)).mul c') (by
      rw [w001372, w001372, w302944, show w277309 A = _ from a, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, e])).imp
        fun _ => Eq.symm)
  have f : ∀ {x x' u}, C.w180751 σ x x' u → ∀ a, (∀ x ∈ D.X, w776185 D x a) → v080706 u *ᵥ w342685 a = w342685 a := fun m a k =>
    let ⟨d, A, _, p, e, _⟩ := w404253 a a
    (w880908 (C.wf _ _ _ _ m).2.2.2.1).1 ⟨d, A, A, p, e, e, fun N p => ((C.wf _ _ _ _ m).2.2.2.2 N p A).2 fun x b => by
      rw [e, show w729349 ((d : ℚ) • a) = (d : ℝ) • w729349 a from funext fun i => by simp [w729349], mulVec_smul, k x b, smul_zero]⟩
  refine ⟨⟨i, z w'.c w.symm.c (by rw [l, mul_assoc, w.i, mul_one]) h.1.2⟩, ⟨w886663 i, z w.c w'.symm.c ?_ h.2.1.2⟩,
    fun a k => w897329 ?_⟩
  · rw [← one_mul (v080706 u), ← w035830, ← nonsing_inv_mul _ (w823828 i), w700150, mul_assoc (w693447 β⁻¹), ← l, mul_assoc (w693447 β⁻¹),
      mul_assoc (v080706 v), ← w700150, mul_eq_one_comm.1 (w136914 h), w035830, mul_one, mul_assoc, w'.i, mul_one]
  rw [← w016542, ← f m a k, mulVec_mulVec, ← l, ← mulVec_mulVec, w016542, h.2.2 a k, f m' a k, f m a k]

theorem w501155 : w919173 := fun D C ζ l q j Y 𝒜 m b h => by
  obtain ⟨q0, lq, hY⟩ := h.w269440
  obtain ⟨k, a, a1, a2, a3, w560602⟩ := v302180 q0 fun α i => (h.den α i).1
  have d := fun ω => (h.den _ (a2 ω)).1
  have w314287 : 0 < 3 * q ^ 3 := by positivity
  have w278414 : q ∣ 3 * q ^ 3 := (dvd_pow_self q three_ne_zero).mul_left 3
  let M : Submonoid (w427199 D.n ℤ × Equiv.Perm (Fin k)) :=
    { carrier := {p | w161820 q p.1 ∧ (∀ z, w217210 q (p.1 * ad D.L ℤ z) (ad D.L ℤ (p.1 *ᵥ z) * p.1) ∧
        ((∀ x ∈ D.X, w776185 D x (w684624 z)) → ∀ i, (q : ℤ) ∣ (p.1 *ᵥ z - z) i)) ∧ ∀ ω, w379601 q p.1 (a ω) (a (p.2 ω))}
      one_mem' := ⟨w908662 (one_mem _), fun z => ⟨by simpa using w608540, fun _ i => by simp⟩, fun _ => .v122109⟩
      mul_mem' := fun {p p'} r r' => ⟨r.1.mul r'.1, fun z => ⟨by
        have := w587449 (w608540 (A := p.1)) (r'.2.1 z).1
        rw [← mul_assoc, ← mul_assoc] at this
        simpa only [mul_assoc, mulVec_mulVec, Prod.fst_mul] using w917721 this (w587449 (r.2.1 _).1 w608540), fun c i => by
        have := dvd_add (w380002.w673965 p.1 ((r'.2.1 z).2 c) i) ((r.2.1 z).2 c i)
        rwa [← Pi.add_apply, mulVec_sub, sub_add_sub_cancel, mulVec_mulVec] at this⟩, fun ω => (r.2.2 _).mul (r'.2.2 ω)⟩ }
  have w113447 : ∀ {σ x x' u}, C.w180751 σ x x' u → w161820 q (u (3 * q ^ 3)) := fun m =>
    let ⟨_, _, c⟩ := C.inv _ _ _ _ m
    ⟨w917721 (w125699 ((C.wf _ _ _ _ m).2.2.2.1 3 _ w314287 (dvd_mul_right _ _))) (C.wf _ _ _ _ m).2.2.1, .of_mul_eq_one _
      ((map_mul (w517237 _ q) _ _).symm.trans ((w014140.1 (w825642 w278414 (w641549 (c _ w314287)))).trans (map_one (w517237 _ q))))⟩
  obtain ⟨G, red, g1, g2⟩ := v467982 ((MonoidHom.snd _ _).comp M.subtype) (((w517237 D.n l).toMonoidHom.comp (.fst _ _)).comp M.subtype)
    fun p e => (w014140.1 (h.core p.1.1 (w073250 p.2.1.2) (fun z => (p.2.2.1 z).1) (fun z => (p.2.2.1 z).2) fun α i => by
      obtain ⟨ω, δ, c, f⟩ := w560602 α i
      obtain ⟨s, -, r⟩ := p.2.2.2 ω
      rw [show p.1.2 = 1 from e, Equiv.Perm.one_apply, f] at r
      refine ⟨δ⁻¹.1 * s * δ.1, show α * w622489 _ _ = w622489 _ _ * α from ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← show _ = w622489 _ s * (w622489 _ δ.1 * α) from r, ← mul_assoc, ← mul_assoc,
        show w622489 _ δ⁻¹.1 * w430843 δ = 1 from (w619373 δ).2, one_mul])).trans (map_one (w517237 _ l))
  have w145165 : ∀ {w w'} {π π' : Equiv.Perm (Fin k)}, (w, π) ∈ M → (w', π') ∈ M → w217210 (3 * q ^ 3) w w' → π = π' := fun r r' c =>
    Equiv.ext fun ω => a3 _ _ (snd q0 (r.2.2 ω) (r'.2.2 ω) c (d _) (d _) (d _))
  have mk : ∀ {σ x x' u} (P : Fin k → Fin k → Prop), C.w180751 σ x x' u → (∀ ω, ∃ ω', w379601 q (u (3 * q ^ 3)) (a ω) (a ω') ∧ P ω ω') →
      ∃ g : G, (u (3 * q ^ 3), g.1) ∈ M ∧ red g = w293067 l (u l) ∧ ∀ ω, P ω (g.1 ω) := fun {_ _ _ u} P m e => by
    choose f f1 f2 using e
    have r : (u (3 * q ^ 3), Equiv.ofBijective f (Finite.injective_iff_bijective.1 fun ω ω' e =>
        a3 _ _ ((f1 ω).v206528 (e ▸ f1 ω') (d _) (d _)))) ∈ M := ⟨w113447 m, fun z => ((C.wf _ _ _ _ m).2.2.2.2 _ w314287 z).imp (w825642 w278414)
      fun c k i => (Int.natCast_dvd_natCast.2 w278414).trans (c k i), f1⟩
    obtain ⟨g, e, e'⟩ := g2 ⟨_, r⟩
    exact ⟨g, e ▸ r, e'.trans (w014140.1 ((C.wf _ _ _ _ m).2.2.2.1 l _ w314287 (lq.trans w278414))).symm, e ▸ f2⟩
  choose ι w674330 w399631 w514551 using fun γ : D.w499190 3 => mk (fun ω ω' => ∃ δ ∈ D.w499190 3, a ω' * w430843 γ.1 = w430843 δ * a ω)
    ((w964141 C).one' (mem_connectedComponentIn D.mem) γ.2) fun ω => by
      obtain ⟨ω', δ, c, e⟩ := w560602 _ (h.w754151 _ (a2 ω) _ (inv_mem γ.2)).1
      replace e : a ω' * w430843 γ.1 = w430843 δ * a ω := by
        rw [e, mul_assoc, mul_assoc, show w430843 γ.1⁻¹ * w430843 γ.1 = 1 from (w619373 γ.1).2, mul_one]
      exact ⟨ω', ⟨_, w908662 c, e⟩, δ, c, e⟩
  choose t ht using fun g : G => g1 g g.2
  obtain ⟨p, p1, p2⟩ := h.small
  refine ⟨⟨k, j, G, red, .mk' ι fun γ δ => Subtype.ext (w145165 (w674330 _) (M.mul_mem (w674330 γ) (w674330 δ)) w608540), fun x p => b (a p.2) p.1 x,
    ⟨a1.trans hY, (v728609 q0 (fun g => (t g).1.1) fun g g' c => Subtype.ext ((ht g).symm.trans ((w145165 (t g).2 (t g').2 c).trans
      (ht g')))).2.trans hY⟩, fun p => (h.den _ (a2 _)).2 _, w399631, fun γ x c z ω i => ?_, fun σ x x' u c m => ?_,
    fun i => ⟨p, p1, fun x c z s => p2 _ (a2 _) i x c z _⟩, fun x c ω ω' e => a3 _ _ (h.sep _ (a2 _) _ (a2 _) x c e)⟩⟩
  · obtain ⟨δ, f, e⟩ := w514551 γ ω
    have := ((h.w754151 _ (a2 ((ι γ).1 ω)) _ γ.2).2 z x c).2 i
    rwa [e, ((h.w754151 _ (a2 ω) δ f).2 z x c).1] at this
  refine (mk (fun ω ω' => ∀ i z, σ (b (a ω) z x / C.θ 3 x i ^ j) = b (a ω') z x' / C.θ 3 x' i ^ j) m fun ω => ?_).imp
    fun g r => ⟨r.2.1, fun i z ω => r.2.2 ω i z⟩
  obtain ⟨β, f, ⟨y, y', v, m', e⟩, r⟩ := h.w670872 σ x x' u c m _ (a2 ω)
  obtain ⟨ω', δ, f', e'⟩ := w560602 β f
  obtain ⟨A, hA⟩ := w863114 (d ω).1.2
  obtain ⟨B, hB⟩ := w863114 (h.den β f).1.1.2
  have c1 := (C.wf _ _ _ _ m).2.2.2.1
  have c2 := (C.wf _ _ _ _ m').2.2.2.1
  refine ⟨ω', e' ▸ (lift q0 (d ω) hA hB (w113447 m') (w125699 ((w660785 c1 c2).2 ?_ _ w314287))).left f', fun i z => ?_⟩
  · rw [show w277309 A = _ from hA, show w277309 B = _ from hB, map_nsmul, map_nsmul, mul_smul_comm, smul_mul_assoc, (w394899 c1 c2).1 e]
  rw [r, e', ((h.w754151 β f δ f').2 z x' (C.wf _ _ _ _ m).2.1).1]

end w581521.w624951.E
