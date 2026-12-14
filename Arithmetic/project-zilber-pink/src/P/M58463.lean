import P.M46803
import P.M63646

set_option autoImplicit false
noncomputable section
namespace w581521.w438664.Q
open Matrix w581521.w380013 w581521.w380013.K w581521.L Filter Topology w581521.w234091 w581521.w234091.v747052
open w692049 (w042895 v558972 v080436 w277309)
open w933418 (w940399 v159054 v083616)
variable {D : w063846} {C : D.v410370} {p : ℕ}

section
variable {s : w681938} {E E' : w196953 s D} {q : w427199 s.s.N ℂ} {Z : w295602 s.s.N ℂ} {y : w295602 D.n ℝ}
theorem w335543 (a : v071449 s E 0 y) (b : v071449 s (q * E) 0 y) : Lie.v298013 s.H.L q ∧ w925180 s.H s.μ q := by
  obtain ⟨q', c, d, e⟩ := w443893 a b
  obtain ⟨-, ⟨S, h⟩, -⟩ := w106151.1 a
  obtain rfl : q = q' := ext_iff_mulVec.2 fun z => by
    rw [← h.w410163 z, mulVec_mulVec (S *ᵥ z), mulVec_mulVec (S *ᵥ z)]; exact congrArg (· *ᵥ _) e
  exact ⟨c, d⟩
theorem w844043 {d α} (a : v071449 s E Z y) (k : w940399 D D d α) (e : E' * v083616 α = E) : v071449 s E' Z (v159054 α y) :=
  w568379.1 (w930579 (w568379.2 a) k ((Matrix.mul_assoc _ _ _).trans (congrArg _ e)))
theorem w485094 (a : v071449 s E Z y) (b : Lie.v298013 s.H.L q) (f : w925180 s.H s.μ q) : v071449 s (q * E) (q *ᵥ Z) y := by
  have := w020202 (w568379.2 a) b f
  rwa [← Matrix.mul_assoc, show q * ex s.H (-Z) = ex s.H (q *ᵥ -Z) * q by
    simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, b.2, (SemiconjBy.pow_right (b.2 (-Z)) 2).eq, mul_one,
      one_mul], mulVec_neg, Matrix.mul_assoc, w568379] at this
end

theorem w071755 (pd : v499387) (w779923 : w628073) (lp : w689893) (w384715 : w356848) (w485162 : F.w814132) {d M α x x'} (b : w940399 D D d α) (m : 0 < M) (h3 : 3 ∣ M)
    (w382937 : x ∈ D.X) (w404413 : x' ∈ D.X) (h : ∀ j (P : MvPolynomial (Fin (C.r M) × Fin (C.r M)) ℂ), P.IsHomogeneous j →
      (∀ z ∈ D.X, MvPolynomial.eval (fun a => C.θ M z a.1 * C.θ M (v159054 α z) a.2) P = 0) →
      MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P = 0) :
    ∃ γ ∈ D.w499190 M, ∃ γ' ∈ D.w499190 M, x' = v089970 γ' (v159054 α (v089970 γ x)) := by
  obtain ⟨D₂, ι, w634831⟩ := pd D D
  obtain ⟨V, -, v1, v2⟩ := (w485162 D ⊤ x).1 ⟨w382937, fun _ _ _ _ => trivial, fun _ _ => w380013.w889875 _⟩
  obtain ⟨G, hG⟩ := (w779923 D D D₂ ι w634831).1 V α
  have w656176 := ((w779923 D D D₂ ι w634831).2.2 V α G hG).2.1
  obtain ⟨T, t1, t2⟩ := (w384715 D D D₂ ι w634831 C C M V α G x (w343542 α *ᵥ x) m h3 ⟨v1, b.2.1.2 x w382937, fun a _ => ⟨fun a' _ =>
    (w097091 b.2.1 a a').symm, by rw [← w506176]; exact (w954675.w059037 (w381899 b.2.1) _ _).symm⟩⟩ hG).1.1
  have sg : ∀ x x', w228768 ι (C.θ M) (C.θ M) (v780494 ι x x') = fun a => C.θ M x a.1 * C.θ M x' a.2 := fun x x' =>
    funext fun a => by simp only [w228768, w556606, w682564]
  obtain ⟨γ, g1, z, w617143, w020316⟩ := t2.ge (show v780494 ι x x' ∈ _ from ⟨(w634831.2.1 x x').2 ⟨w382937, w404413⟩, fun _ u => by
    obtain ⟨j, P, w630743, -, rfl⟩ := t1 u
    simp only [sg]
    refine h j P w630743 fun z c => ?_
    rw [← sg]
    exact (t2.le ⟨1, one_mem _, _, ⟨(w634831.2.1 _ _).2 ⟨c, b.2.1.2 _ c⟩, by
      rw [w131333, w656176]; exact ⟨(v2.ge ⟨c, w380013.w889875 _⟩).2, (mulVec_sub _ _ _).symm⟩⟩, (w964983.P.v834731 _).symm⟩).2 _ u⟩)
  obtain ⟨γ₁, a1, γ₂, a2, a3⟩ := ((lp D D D₂ ι w634831).1 M γ h3).1 g1
  obtain ⟨z₁, z₂, rfl⟩ := w738141 (e := ι) z
  rw [v089970, a3, w759613 _ Int.cast_zero, w560952, w479460] at w020316
  have w209388 := w617143.2
  rw [w131333, w656176, mulVec_sub, sub_left_inj] at w209388
  refine ⟨_, inv_mem a1, γ₂, a2, w020316.2.trans (congrArg (v089970 γ₂) ?_)⟩
  rw [show x = v089970 γ₁ z₁ from w020316.1, ← w964983.P.w963817, inv_mul_cancel, w964983.P.v834731]
  exact w209388.2
theorem w999132 (pd : v499387) (w779923 : w628073) (lp : w689893) (w384715 : w356848) (w485162 : F.w814132) : w856973 := fun ln w962180 w353206 pos li D C g w996693 => by
  obtain ⟨c₁, h, pos⟩ := pos D C g w996693
  obtain ⟨c₂, -, li⟩ := li D C g w996693
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have w382937 := ((p2 _ _ (((p2 U h l).2 _ (w403997 (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have w404413 := ((p2 _ _ (((p2 U' h' l').2 _ (w403997 (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := w449071 (j := 1) s
  obtain ⟨Z', s', z⟩ := w449071 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 v387606.ne_zero)) z
  subst e1
  have w603763 := (p2 U h l).1 M k y E a
  have w694113 : h⁻¹ * E' * v083616 α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have w033666 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := w335543 (q := h'⁻¹ * h) (w930579 w603763 b w694113) (by rw [w033666]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := w267591 ln w603763 s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : w433119 e.tow681938 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => v159054 α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (v071449 e.tow681938 · · (v159054 α (w z))) w033666 (mulVec_smul _ z Z)).mp (w485094 (w844043 u b w694113) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, w085608, f1⟩ := (w962180 D C p e.v k₀ M wt m.1 m.2.1).2.1 x w382937
  obtain ⟨κ', f', w176980, w611070⟩ := (w962180 D C p e.v k₀ M wt m.1 m.2.1).2.1 x' w404413
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (w611070 a)
  obtain ⟨v, w573381⟩ := w977724 w353206 e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [w573381]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [w573381]) r'
  refine w071755 (C := C) pd w779923 lp w384715 w485162 b m.1 m.2.1 w382937 w404413 fun j P w630743 u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← w905297 w630743]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (v159054 α (w z)) * C.θ M (v159054 α (w z)) a.2 /
    C.θ 3 (v159054 α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact w260881 (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x w382937)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero w085608 (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero w176980 (pow_ne_zero _ (s2' a).1.2.1))))

theorem w006465 (w497427 : F.w973823) (w485162 : F.w814132) (c2 : F.w171972) {U y} (o : D.w496948 U y) {γ} (g : γ ∈ D.w499190 3)
    (e : v089970 γ '' D.v460018 U y = D.v460018 U y) : (∀ z ∈ D.w481399 U, w430843 γ *ᵥ z = z) ∧ ∀ a ∈ U, w430843 γ *ᵥ a ∈ U := by
  obtain ⟨V, l, t, w⟩ := (w485162 D U y).1 o
  obtain ⟨w456038, w475049⟩ := c2 D V y γ g t (w.symm ▸ e)
  refine ⟨fun z m => w475049 z (w860166.2 fun x a => w860166.1 m x (l a)), fun z k => ?_⟩
  have q : w398963 V ⊓ D.pp y = w398963 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (w156905.2 l)) (by
    rw [w396689 o, w396689 t.1]; exact Nat.mul_le_mul_left 2 ((w497427 D U y o).2.1 V t.1 w.ge).1)
  obtain ⟨b, w747348, w583709⟩ := w582146 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (w585499 t.1 _ (w663332 a) (w630102 k)) j)) z
  have c := sub_mem k (l w747348)
  rw [← add_sub_cancel b z, mulVec_add]
  generalize z - b = u at w583709 c
  have n : ∀ x, (∀ r ∈ w398963 V, ad D.L ℝ x *ᵥ r ∈ w398963 V) → ad D.L ℝ x *ᵥ w729349 u ∈ w398963 U ⊓ D.pp y → ad D.L ℝ x *ᵥ w729349 u = 0 :=
    fun x a m => w585499 t.1 _ (q.ge m).1 fun r d => by rw [w519622, w630102 w583709 _ (a r d), neg_zero]
  have h := n y (w922871 t.1.2.2) ⟨o.2.2 _ c, _, rfl⟩
  rw [w475049 u (w860166.2 fun x a => (w605519 _ _).trans (neg_eq_zero.2 (t.2 ((⊥ : w508236 D.n).comap (ad D.L ℚ u).mulVecLin)
    (fun a (m : _ = 0) b (m' : _ = 0) => (v511422 u a b).trans (by
      rw [show ad D.L ℚ u *ᵥ a = 0 from m, show ad D.L ℚ u *ᵥ b = 0 from m', w611040]; simp)) (fun x ⟨a, v, e⟩ =>
        w034229.2 (by
          rw [← w691207, w605519, n x (w383338 t.1.2.1 x a) ⟨w383338 o.2.1 x (w156905.2 l a) _ (w663332 c), ad D.L ℝ v *ᵥ w729349 u, by
            rw [← e, mulVecLin_apply, mulVecLin_apply, v511422, h, mulVec_zero, add_zero]⟩, neg_zero]
          exact zero_mem _)) a)))]
  exact add_mem (l (w456038.le ⟨b, w747348, rfl⟩)) c
theorem v111333 {α : Type} {T : Set α} (f : T.Finite) (R : ℕ → α → Prop) (h3 : v080436 p 3) (h : ∀ M, v080436 p M → ∃ a ∈ T, R M a) :
    ∃ a, ∀ M, v080436 p M → ∃ M', v080436 p M' ∧ M ∣ M' ∧ R M' a := by
  by_contra! c
  choose M m k using c
  have l : v080436 p (3 * ∏ a ∈ f.toFinset, M a) := ⟨mul_pos three_pos (Finset.prod_pos fun a _ => (m a).1), dvd_mul_right _ _,
    h3.2.2.mul_left (Nat.Coprime.prod_left fun a _ => (m a).2.2)⟩
  obtain ⟨a, t, r⟩ := h _ l
  exact k a _ l ((Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 t)).mul_left _) r
theorem w249263 {j M M' : ℕ} {k : w427199 D.n (w119390 p)} (h : M ∣ M') : w357067 D j M' k ⊆ w357067 D j M k := fun _ a =>
  ⟨a.1, w206640.2 fun q => (w206640.1 a.2 q).mono (w631263 q h)⟩
theorem w874861 (w497427 : F.w973823) (w485162 : F.w814132) (c2 : F.w171972) (w331580 : F.w410663) : w694080 := by
  intro D p _ U t y j z k hk h3 G h
  have o := w115923 G.1
  have w166225 : v080436 p 3 := ⟨three_pos, dvd_rfl, w915672 h3⟩
  obtain ⟨T, hT⟩ := (w856632 D (p ^ j) 3 three_pos).1
  obtain ⟨⟨β, Y⟩, r⟩ := v111333 ((T.finite_toSet.sep fun β => v159054 β z ∈ D.X).biUnion fun β b => ((w331580 D U y o).1 {v159054 β z}
    (Set.singleton_subset_iff.2 b.2) isCompact_singleton).image (Prod.mk β)) (fun M a => ∃ x ∈ D.v460018 U y, ∃ β ∈ w357067 D j M k,
      z = v159054 β x ∧ ∃ δ ∈ D.w499190 3, β * (w430843 δ * a.1) = 1 ∧ v089970 δ⁻¹ '' D.v460018 U y = a.2) w166225 fun M m => by
    obtain ⟨x, a, β, b, rfl⟩ := h M m
    obtain ⟨β', b', δ, d, e⟩ := hT _ (w991288 b.1)
    have u : v089970 δ⁻¹ x = v159054 β' (v159054 β x) := by
      rw [← w964983.P.v834731 (v159054 β' _), ← inv_mul_cancel δ, w964983.P.w963817, ← w149260 δ, ← w354353, ← e, ← w354353, w840396 b.1, w221738]
    have i := (w257436.1 (inv_mem d)).1
    exact ⟨(β', _), Set.mem_biUnion (x := β') ⟨b', u ▸ w964983.P.w893910 i a.1⟩ ⟨_, ⟨⟨_, i, rfl⟩, _, ⟨x, a, u⟩, rfl⟩, rfl⟩,
      x, a, β, b, rfl, δ, d, e ▸ w518282 b.1, rfl⟩
  obtain ⟨M₀, -, m0, x, a, β₀, b, e, δ₀, d, u, v⟩ := r 3 w166225
  have : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ w ∈ D.w499190 3, v089970 w '' D.v460018 U y = D.v460018 U y ∧ ∃ β ∈ w357067 D j M k, β * w430843 w = β₀ :=
    fun M m c => by
      obtain ⟨M', -, m', -, -, β₁, b', -, δ, d', u', v'⟩ := r (3 * M) ⟨by omega, dvd_mul_right _ _, w166225.2.2.mul_left c⟩
      refine ⟨δ * δ₀⁻¹, mul_mem d' (inv_mem d), ?_, β₁, w249263 ((dvd_mul_left _ _).trans m') b',
        (IsUnit.of_mul_eq_one_right _ u).mul_right_cancel ?_⟩
      · simpa only [Set.image_image, ← w964983.P.w963817, mul_inv_cancel, w964983.P.v834731, Set.image_id'] using
          congrArg (v089970 δ '' ·) (v.trans v'.symm)
      · rw [u, mul_assoc, ← mul_assoc (w430843 _), ← w697218, inv_mul_cancel_right, u']
  choose! w w247127 w187560 β₁ w850106 w392929 using this
  refine ⟨x, a, w, β₀, w249263 m0 b, e, fun M m c => w206640.2 fun q => ?_, fun M m => ?_⟩
  · have := ((w238908 (norm_nonneg _)).w040872 (w206640.1 (w850106 M m c).2 q).symm (norm_nonneg _) (K.w367226 (w520097 h3 hk))
      (w274327 v387606 (w850106 M m c).1)).mul (w719297 (w M)) (norm_nonneg _) one_pos.le
    rwa [mul_one, w994853 h3 hk.1, sub_mul, one_mul, mul_assoc, ← w439922, w392929 M m c] at this
  obtain ⟨s1, s2⟩ := w006465 w497427 w485162 c2 o (w247127 M m.1 m.2.2) (w187560 M m.1 m.2.2)
  exact ⟨⟨w247127 M m.1 m.2.2, funext fun i => Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_mulVec _ t i).trans
    (congrFun (s1 (w684624 t) (w860166.2 fun a b => by rw [w605519, G.2.2.1 a b, neg_zero])) i)), s2⟩, _, w850106 M m.1 m.2.2, by
      rw [← w149260, ← w354353, w392929 M m.1 m.2.2, e]⟩

end w581521.w438664.Q
