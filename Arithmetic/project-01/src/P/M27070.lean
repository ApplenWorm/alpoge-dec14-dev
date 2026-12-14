import P.M76098
set_option autoImplicit false

namespace w740347.w761908
open MvPolynomial IntermediateField Filter w955610 E291425 w955610.w496948
noncomputable section

section
variable {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V'] {g : V → V} {δ : ℕ} {y : V}
def v747052 (K : Type) [Field K] [Module K V] (g : V → V) (y : V) : Prop := ∃ (m n : ℕ) (c : K), m < n ∧ g^[n] y = c • g^[m] y
variable (hg : ∀ (c : K) y, g (c • y) = c ^ δ • g y)
include hg
theorem w498025 (n : ℕ) (c : K) (y : V) : g^[n] (c • y) = c ^ δ ^ n • g^[n] y := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hg, ← pow_mul, pow_succ]
theorem v747052.smul (h : v747052 K g y) {c : K} (hc : c ≠ 0) : v747052 K g (c • y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, c ^ δ ^ n * e * (c ^ δ ^ m)⁻¹, h1, by
    rw [w498025 hg, w498025 hg, h2, smul_smul, smul_smul, inv_mul_cancel_right₀ (pow_ne_zero _ hc)]⟩
theorem v747052.v987712 (h : v747052 K g y) : v747052 K g (g y) := by
  obtain ⟨m, n, e, h1, h2⟩ := h
  exact ⟨m, n, e ^ δ, h1, by
    rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, Function.iterate_succ_apply', Function.iterate_succ_apply',
      h2, hg]⟩
theorem v747052.lift (h : v747052 K g y) (hδ : δ ≠ 0) {g' : V' → V'} {r : ℕ} {Z : V → V' → Prop} (step : ∀ v z, Z v z → Z (g v) (g' z))
    (scale : ∀ v z (c : K), c ≠ 0 → Z v z → Z (c • v) (c ^ r • z)) (fin : ∀ v, {z | Z v z}.Finite) {w : V'} (hw : Z y w) :
    v747052 K g' w := by
  obtain ⟨m, p, c, hc, he⟩ : ∃ (m p : ℕ) (c : K), c ≠ 0 ∧ g^[p + 1] (g^[m] y) = c • g^[m] y := by
    obtain ⟨m, n, c, h1, h2⟩ := h
    rcases eq_or_ne c 0 with rfl | hc
    · exact ⟨n, 0, 1, one_ne_zero, by rw [h2, w498025 hg]; simp [hδ]⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_lt h1
      exact ⟨m, p, c, hc, by rw [← h2, ← Function.iterate_add_apply, add_comm, add_assoc]⟩
  have key : ∀ s, ∃ e : K, e ≠ 0 ∧ g^[(p + 1) * s + m] y = e • g^[m] y := fun s => by
    induction s with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      obtain ⟨e, h1, h2⟩ := ih
      exact ⟨e ^ δ ^ (p + 1) * c, mul_ne_zero (pow_ne_zero _ h1) hc, by
        rw [show (p + 1) * (s + 1) + m = (p + 1) + ((p + 1) * s + m) by ring, Function.iterate_add_apply, h2, w498025 hg, he,
          smul_smul]⟩
  choose e e0 e1 using key
  have it : ∀ t, Z (g^[t] y) (g'^[t] w) := fun t => by
    induction t with
    | zero => exact hw
    | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact step _ _ ih
  obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun s : ℕ => (e s)⁻¹ ^ r • g'^[(p + 1) * s + m] w)
    (fun s => by
      have := scale _ _ _ (inv_ne_zero (e0 s)) (it ((p + 1) * s + m))
      rwa [e1, inv_smul_smul₀ (e0 s)] at this) (fin (g^[m] y))
  refine ⟨_, _, e b ^ r * (e a)⁻¹ ^ r, Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h1 p.succ_pos) m, ?_⟩
  rw [← smul_smul, show _ • _ = _ • _ from h2, inv_pow, smul_inv_smul₀ (pow_ne_zero _ (e0 b))]
end

theorem v501751 {M δ : ℕ} {k : Type} [Field k] {F : Fin (M + 1) → w387038 M k} (hF : ∀ j, (F j).IsHomogeneous δ) (c : k)
    (y : Fin (M + 1) → k) : v987712 F (c • y) = c ^ δ • v987712 F y := funext fun j => v526583 (hF j) c y

variable {σ : w816080} {ι ι' : Type}

theorem w418405 {T : Type} {φ : σ.I → T → Prop} (h : ∀ u : σ.I → T, ∀ᶠ i in σ.U, φ i (u i)) : ∀ᶠ i in σ.U, ∀ a, φ i a :=
  by_contra fun hn => by
  obtain ⟨u, hu⟩ := ((Ultrafilter.eventually_not.2 hn).mono fun i h => not_forall.1 h).choice
  obtain ⟨i, a, b⟩ := (hu.and (h u)).exists
  exact a b
def v512875 (y : ι → σ.Q) (i : σ.I) : ι → w687479 := fun j => σ.rep (y j) i
def w656176 (u : σ.I → ι → w687479) : ι → σ.Q := fun j => ((fun i => u i j : σ.I → w687479) : σ.Q)
theorem w580821 [Finite ι] (u : σ.I → ι → w687479) : ∀ᶠ i in σ.U, v512875 (w656176 u) i = u i :=
  (eventually_all.2 fun j => σ.w992459 fun i => u i j).mono fun _ h => funext h
theorem w776258 [Finite ι] (c : σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, v512875 (c • y) i = σ.rep c i • v512875 y i :=
  (eventually_all.2 fun j => σ.w554532 c (y j)).mono fun _ h => funext h
def w384715 (P : MvPolynomial ι σ.Q) : MvPolynomial ι (σ.I → w687479) := ∑ α ∈ P.support, monomial α (σ.rep (P.coeff α))
def v780494 (P : MvPolynomial ι σ.Q) (i : σ.I) : MvPolynomial ι w687479 := MvPolynomial.map (Pi.evalRingHom (fun _ => w687479) i) (w384715 P)
open Classical in
theorem w628896 (P : MvPolynomial ι σ.Q) (i : σ.I) (α : ι →₀ ℕ) :
    (v780494 P i).coeff α = if P.coeff α = 0 then 0 else σ.rep (P.coeff α) i := by
  rw [v780494, coeff_map, w384715]
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs <;> rfl
theorem w442019 (P : MvPolynomial ι σ.Q) (α : ι →₀ ℕ) : ∀ᶠ i in σ.U, σ.rep (P.coeff α) i = (v780494 P i).coeff α :=
  (σ.w075572 (P.coeff α)).mono fun i h => by
    rw [w628896]
    split_ifs with e
    exacts [h.2 e, rfl]
theorem w551258 {P : MvPolynomial ι σ.Q} {δ : ℕ} (h : P.IsHomogeneous δ) (i : σ.I) : (v780494 P i).IsHomogeneous δ := fun α hα =>
  h fun e => hα (by rw [w628896, if_pos e])
theorem w093413 (P : MvPolynomial ι σ.Q) (y : ι → σ.Q) : ∀ᶠ i in σ.U, σ.rep (aeval y P) i = aeval (v512875 y i) (v780494 P i) := by
  have e : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) (w384715 P) = P := by
    rw [w384715, map_sum]
    exact (Finset.sum_congr rfl fun α _ => (map_monomial _ _ _).trans (congrArg _ (σ.w940832 _))).trans P.as_sum.symm
  have e' := map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) (fun j => σ.rep (y j)) (w384715 P)
  rw [e, show (Germ.coeRingHom (σ.U : Filter σ.I) ∘ fun j => σ.rep (y j)) = y from funext fun j => σ.w940832 _] at e'
  exact (σ.w041691 e'.symm).mono fun i h => h.trans (map_eval (Pi.evalRingHom (fun _ => w687479) i) _ _)
theorem v853529 [Finite ι] [Finite ι'] (Γ : Ideal (MvPolynomial (ι ⊕ ι') σ.Q)) : ∃ Z : σ.I → (ι → w687479) → (ι' → w687479) → Prop,
    ∀ v z, Γ ≤ w001567 σ.Q (Sum.elim v z) ↔ ∀ᶠ i in σ.U, Z i (v512875 v i) (v512875 z i) := by
  obtain ⟨s, rfl⟩ : Γ.FG := IsNoetherian.noetherian Γ
  refine ⟨fun i v z => ∀ g ∈ s, aeval (Sum.elim v z) (v780494 g i) = 0, fun v z => ?_⟩
  rw [Ideal.span_le, eventually_all_finset]
  refine forall₂_congr fun g _ => (σ.w803784 (a := aeval (Sum.elim v z) g) (b := 0)).trans (eventually_congr ?_)
  filter_upwards [w093413 g (Sum.elim v z), σ.w647756] with i a b
  rw [a, b, show v512875 (Sum.elim v z) i = Sum.elim (v512875 v i) (v512875 z i) from funext fun j => by cases j <;> rfl]

theorem w169362 (D : v930451 σ) (j : Fin (D.M + 1)) : (D.F j).IsHomogeneous D.δ := fun α hα => by_contra fun e => hα (σ.w803784.2 (by
  filter_upwards [D.lim j α, σ.w647756] with i a b
  rw [a, b]; exact by_contra fun h => e (D.w691645 i j h)))
theorem w383852 (D : v930451 σ) (y : Fin (D.M + 1) → σ.Q) : ∀ᶠ i in σ.U, v512875 (v987712 D.F y) i = v987712 (D.f i) (v512875 y i) := by
  filter_upwards [eventually_all.2 fun j => w093413 (D.F j) y, eventually_all.2 fun j => (eventually_all_finite
    (Finsupp.finite_of_nat_weight_le (1 : Fin (D.M + 1) → ℕ) (fun _ => one_ne_zero) D.δ)).2 fun α _ =>
      (D.lim j α).and (w442019 (D.F j) α)] with i a b
  refine funext fun j => (a j).trans (congrArg _ (MvPolynomial.ext _ _ fun α => by_contra fun e => ?_))
  refine e ((b j α (le_of_eq (by_contra fun h => e ?_))).elim fun c d => d.symm.trans c)
  have c : (D.f i j).coeff α = 0 := by_contra fun c => h (D.w691645 i j c)
  rw [c]; exact by_contra fun c => h (w551258 (w169362 D j) i c)

def w731930 (t : σ.I → w687479 ≃ₐ[ℚ] w687479) : σ.Q →+* σ.Q where
  toFun a := ((fun i => t i (σ.rep a i) : σ.I → w687479) : σ.Q)
  map_one' := Germ.coe_eq.2 (σ.w628979.mono fun i h => (congrArg (t i) h).trans (map_one _))
  map_zero' := Germ.coe_eq.2 (σ.w647756.mono fun i h => (congrArg (t i) h).trans (map_zero _))
  map_mul' a b := Germ.coe_eq.2 ((σ.w554532 a b).mono fun i h => (congrArg (t i) h).trans (map_mul _ _ _))
  map_add' a b := Germ.coe_eq.2 ((σ.w296842 a b).mono fun i h => (congrArg (t i) h).trans (map_add _ _ _))
theorem w041353 {a : σ.Q} : w816339 a ↔ ∀ τ ∈ Set.range (w731930 (σ := σ)), τ a = a := by
  refine ⟨?_, fun h => ?_⟩
  · rintro h _ ⟨t, rfl⟩
    exact Eq.trans (Germ.coe_eq.2 (h.mono fun i ⟨q, e⟩ => by show t i _ = _; rw [e, map_ratCast])) (σ.w940832 a)
  · refine (w418405 (φ := fun i (t : w687479 ≃ₐ[ℚ] w687479) => t (σ.rep a i) = σ.rep a i) fun t =>
      Germ.coe_eq.1 ((h _ ⟨t, rfl⟩).trans (σ.w940832 a).symm)).mono fun i h => ?_
    obtain ⟨q, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 h
    exact ⟨q, e.symm.trans (eq_ratCast _ q)⟩

theorem v944768 (D : v930451 σ) {y : Fin (D.M + 1) → σ.Q} (h0 : y ≠ 0) (h1 : D.I ≤ w001567 σ.Q y)
    (h2 : ∀ᶠ i in σ.U, v747052 w687479 (v987712 (D.f i)) (v512875 y i)) {c : σ.Q} (hc : c ≠ 0) (h3 : ∀ j, w816339 (c * y j)) : c • y ∈ D.P := by
  refine ⟨smul_ne_zero hc h0, w835049 D.hom (fun _ _ h _ => h1 h) c, h3, ?_⟩
  filter_upwards [h2, w776258 c y, σ.w075572 c] with i a b d
  show v747052 w687479 (v987712 (D.f i)) (v512875 (c • y) i)
  rw [b]; exact a.smul (v501751 (D.w691645 i)) fun e => hc (d.1 e)

theorem w225675 : w876214 := fun σ D => by
  obtain ⟨L, _, _, x, hx, -⟩ := w278811 D.I D.prime
  have e := w628611.trans hx
  have hδ : D.δ ≠ 0 := (zero_lt_two.trans_le D.two).ne'
  have hd : ∀ G ∉ D.I, ∃ p ∈ D.P, aeval p G ≠ 0 := fun G hG => by_contra fun hn => hG (by
    rw [← sum_homogeneousComponent G]
    refine sum_mem fun m _ => by_contra fun a => ?_
    obtain ⟨p, hp, b⟩ := D.dense _ m (homogeneousComponent_isHomogeneous m G) a
    have := w522291 (x := p) (G := G) (H := 0) (β := 0) (Set.infinite_range_of_injective
      (f := fun n : ℕ => ((n + 1 : ℕ) : σ.Q)) (Nat.cast_injective.comp Nat.succ_injective)) (by
        rintro _ ⟨n, rfl⟩
        rw [zero_mul]
        exact by_contra fun c => hn ⟨_, v944768 D.tov930451 hp.1 hp.2.1 hp.2.2.2 (Nat.cast_ne_zero.2 n.succ_ne_zero) fun j =>
          w041353.2 fun τ hτ => by rw [map_mul, map_natCast, w041353.1 (hp.2.2.1 j) τ hτ], c⟩)
    exact b ((w156598 G m).symm.trans (by rw [this]; simp)))
  obtain ⟨l, hl⟩ : ∃ l, up σ.Q x l ≠ 0 := by
    obtain ⟨p, hp, -⟩ := hd 1 ((Ideal.ne_top_iff_one _).1 D.prime.ne_top)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hp.1
    exact ⟨l, fun h => hl ((aeval_X p l).symm.trans (hp.2.1 (e.le ((aeval_X _ l).trans h))))⟩
  obtain ⟨C⟩ := w511153 (Set.range (w731930 (σ := σ))) (Y := D.P) hδ w432227 (by rw [e]; exact D.hom) hl (w169362 D.tov930451)
    (by rw [e]; exact D.maps) (by rw [e]; exact D.nd) (by rw [e]; exact D.dim) (by rw [e]; exact fun p hp => hp.2.1)
    (by rw [e]; exact hd) fun p hp τ hτ => ⟨fun i => w041353.1 (hp.2.2.1 i) τ hτ, by
      obtain ⟨c, hc⟩ := D.w006465 p hp
      exact ⟨c, fun h => hc.1 (by rw [h, zero_smul]), fun i => w041353.1 (hc.2.2.1 i) τ hτ⟩⟩
  let E : v930451 σ := ⟨C.N, D.δ, D.two, fun i j => v780494 (C.G j) i, fun i j => w551258 (C.w882434 j) i, C.G, fun j α => w442019 _ α, C.I,
    C.prime, C.hom, C.maps, C.nd⟩
  obtain ⟨Z, w512847⟩ := v853529 C.Γ
  have hZ' : ∀ v z, (∀ᶠ i in σ.U, Z i (v i) (z i)) → C.Γ ≤ w001567 σ.Q (Sum.elim (w656176 v) (w656176 z)) := fun v z h => (w512847 _ _).2 (by
    filter_upwards [h, w580821 v, w580821 z] with i a b c
    rwa [b, c])
  have w617143 := w418405 (φ := fun i (u : _ × _) => Z i u.1 u.2 → Z i (v987712 (D.f i) u.1) (v987712 (E.f i) u.2)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      filter_upwards [(w512847 _ _).1 (C.step _ _ (hZ' _ _ h)), w383852 D.tov930451 (w656176 fun i => (u i).1), w383852 E (w656176 fun i => (u i).2),
        w580821 fun i => (u i).1, w580821 fun i => (u i).2] with i a b c d d'
      rw [← d, ← d', ← b, ← c]; exact a
  have w020316 := w418405 (φ := fun i (u : _ × _ × w687479) => u.2.2 ≠ 0 ∧ Z i u.1 u.2.1 → Z i (u.2.2 • u.1) (u.2.2 ^ C.r • u.2.1)) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨c, hc⟩ : ∃ c : σ.Q, ∀ᶠ i in σ.U, σ.rep c i = (u i).2.2 := ⟨_, σ.w992459 fun i => (u i).2.2⟩
      obtain ⟨i, a, b, d⟩ := (h.and (hc.and (σ.w075572 c))).exists
      filter_upwards [(w512847 _ _).1 (C.scale _ _ c (fun e => a.1 (b.symm.trans (d.2 e))) (hZ' _ _ (h.mono fun _ h => h.2))),
        w776258 c (w656176 fun i => (u i).1), w776258 (c ^ C.r) (w656176 fun i => (u i).2.1), w580821 fun i => (u i).1,
        w580821 fun i => (u i).2.1, hc, σ.w244435 c C.r] with i a b c d d' f g
      rwa [b, c, d, d', g, f] at a
  have w209388 := w418405 (φ := fun i (u : _ × (ℕ → _)) => (∀ n, Z i u.1 (u.2 n)) → ¬ Function.Injective u.2) fun u =>
    Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, b, h1, h2⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => w656176 fun i => (u i).2 n)
        (fun n => hZ' _ _ (h.mono fun _ h => h n)) (C.fin (w656176 fun i => (u i).1))
      filter_upwards [w580821 fun i => (u i).2 a, w580821 fun i => (u i).2 b] with i c d f
      exact h1.ne (f (c.symm.trans ((congrArg (v512875 · i) h2).trans d)))
  refine ⟨⟨E, D.κ, D.pos, C.dim, fun y hy => ?_, fun G _ _ hG => ?_⟩, C.lin, C.w619158⟩
  · have a0 : v987712 C.G y ≠ 0 := fun h => hy.1 (C.nd y hy.2.1 h)
    obtain ⟨l, hl⟩ := Function.ne_iff.1 a0
    replace hl : aeval y (C.G l) ≠ 0 := hl
    refine ⟨_, v944768 E a0 (fun P hP => (aeval_bind₁ y C.G P).symm.trans (hy.2.1 (C.maps P hP))) ?_ (inv_ne_zero hl) fun j =>
      w041353.2 fun τ hτ => ?_⟩
    · filter_upwards [hy.2.2.2, w383852 E y] with i a b
      exact b ▸ v747052.v987712 (v501751 (E.w691645 i)) a
    · have := w780236.1 (hy.2.1 (C.twist τ hτ j l))
      have s := w144029 τ τ (fun _ => rfl) fun i => w041353.1 (hy.2.2.1 i) τ hτ
      rw [map_sub, map_mul, map_mul, ← s, ← s, sub_eq_zero] at this
      rw [inv_mul_eq_div, map_div₀, div_eq_div_iff ((map_ne_zero τ).2 hl) hl]
      exact this.trans (mul_comm _ _)
  · obtain ⟨p, hp, z, a1, a2, a3, w560602⟩ := C.dense (G * X 0) fun h => (C.prime.mem_or_mem h).elim hG fun h =>
      X_ne_zero _ (C.lin _ h (isHomogeneous_X _ _))
    rw [map_mul, aeval_X, mul_ne_zero_iff] at w560602
    refine ⟨z, ⟨Function.ne_iff.2 ⟨0, w560602.2⟩, a2, fun j => w041353.2 fun τ hτ => a3 τ hτ j, ?_⟩, w560602.1⟩
    filter_upwards [hp.2.2.2, (w512847 _ _).1 a1, w617143, w020316, w209388] with i w747348 w583709 w462446 w810668 w623347
    exact v747052.lift (v501751 (D.w691645 i)) w747348 hδ (fun v z => w462446 (v, z)) (fun v z c hc h => w810668 (v, z, c) ⟨hc, h⟩)
      (fun v => by_contra fun h => w623347 (v, fun n => (Set.Infinite.natEmbedding _ h n).1)
        (fun n => (Set.Infinite.natEmbedding _ h n).2) (Subtype.val_injective.comp (Set.Infinite.natEmbedding _ h).injective)) w583709

end
end w740347.w761908
