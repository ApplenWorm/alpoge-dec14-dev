module

public import P.M80466

@[expose] public section

namespace w439130.w611278.v160468

open Finset MvPolynomial

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

private theorem w650957 (D : Derivation R A A) (n m : ℕ) (a : A) :
    D^[n] (m • a) = m • D^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, map_nsmul, ih]

private theorem w011531 (D : Derivation R A A) {p : ℕ} (hp : 0 < p) (v : A) :
    D^[p] (v ^ p) = p • D^[p - 1] (v ^ (p - 1) * D v) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  rw [Function.iterate_succ_apply, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul,
    w650957]

private theorem w997867 {ι : Type*} [DecidableEq ι] (D : Derivation R A A)
    (s : Finset ι) (g : ι → A) :
    D (∏ i ∈ s, g i) = ∑ j ∈ s, ∏ i ∈ s, Function.update g j (D (g j)) i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∏ i ∈ s, Function.update g a (D (g a)) i = ∏ i ∈ s, g i :=
      prod_congr rfl fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ha) _ _
    have hj : ∀ j ∈ s, ∏ i ∈ insert a s, Function.update g j (D (g j)) i =
        g a * ∏ i ∈ s, Function.update g j (D (g j)) i := fun j hj => by
      rw [prod_insert ha, Function.update_of_ne (ne_of_mem_of_not_mem hj ha).symm]
    rw [prod_insert ha, Derivation.leibniz, ih, sum_insert ha, prod_insert ha,
      Function.update_self, hs, sum_congr rfl hj, ← mul_sum, smul_eq_mul, smul_eq_mul]
    ring

private theorem w784458 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Derivation R A A) (n : ℕ) (f : ι → A) :
    D^[n] (∏ i, f i) = ∑ w : Fin n → ι, ∏ i, D^[#{k | w k = i}] (f i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    simp_rw [w997867]
    rw [sum_comm, ← (Fin.consEquiv fun _ => ι).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => sum_congr rfl fun w _ => prod_congr rfl fun i _ => ?_
    have hcard : #{k | (Fin.cons j w : Fin (n + 1) → ι) k = i} =
        #{k | w k = i} + if j = i then 1 else 0 := by
      simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      ring
    simp only [Fin.consEquiv_apply, hcard]
    by_cases h : j = i
    · subst h
      simp [Function.iterate_succ_apply']
    · simp [h, Function.update_of_ne (Ne.symm h)]

private theorem w471642 {G α M : Type*} [AddGroup G] [Fintype G]
    [AddAction G α] [Fintype α] [AddCommMonoid M] (f : α → M)
    (hf : ∀ (g : G) x, f (g +ᵥ x) = f x) (w559697 : ∀ (g : G) x, g +ᵥ x = x → g = 0 ∨ f x = 0) :
    ∃ c, ∑ x, f x = Fintype.card G • c := by
  classical
  refine ⟨∑ ω : AddAction.orbitRel.Quotient G α, f ω.out, ?_⟩
  rw [smul_sum, ← sum_fiberwise univ fun x => (Quotient.mk'' x : AddAction.orbitRel.Quotient G α)]
  refine sum_congr rfl fun ω _ => ?_
  have w423081 : univ.filter (fun x => (Quotient.mk'' x : AddAction.orbitRel.Quotient G α) = ω) =
      univ.image fun g : G => g +ᵥ ω.out := by
    ext x
    rw [mem_filter, mem_image, ← AddAction.orbitRel.Quotient.mem_orbit,
      AddAction.orbitRel.Quotient.orbit_eq_orbit_out _ Quotient.out_eq', AddAction.mem_orbit_iff]
    simp
  rw [w423081]
  by_cases h0 : f ω.out = 0
  · rw [h0, smul_zero]
    exact sum_eq_zero <| by simp [hf, h0]
  rw [sum_image fun g _ g' _ h => ?_]
  · simp [hf, card_univ]
  · obtain h | h := w559697 (-g' + g) ω.out (by rw [add_vadd, h, neg_vadd_vadd])
    · exact (neg_add_eq_zero.mp h).symm
    · exact absurd h h0

private theorem w631847 {p : ℕ} [Fact p.Prime] {g : ZMod p × ZMod p}
    {u : ZMod p → ZMod p} (h : ∀ x, u (x + g.2) + g.1 = u x) (hg : g ≠ 0) :
    Function.Bijective u ∨ ∃ j, ∀ x, u x = j := by
  obtain ⟨a, b⟩ := g
  dsimp only at h
  by_cases hb : b = 0
  · subst hb
    have ha : a = 0 := by simpa using h 0
    exact (hg (Prod.ext ha rfl)).elim
  have hk : ∀ k : ℕ, u (k * b) = u 0 - k * a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := h (k * b)
      rw [Nat.cast_succ, add_one_mul]
      linear_combination this + ih
  have hy : ∀ y, u y = u 0 - y / b * a := fun y => by
    have := hk (y / b).val
    rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hb] at this
  by_cases ha : a = 0
  · exact Or.inr ⟨u 0, fun y => by rw [hy y, ha, mul_zero, sub_zero]⟩
  refine Or.inl (Finite.injective_iff_bijective.mp fun y y' w315725 => ?_)
  rw [hy y, hy y'] at w315725
  exact (div_left_inj' hb).mp (mul_right_cancel₀ ha (sub_right_injective w315725))

private theorem w599373 {p : ℕ} {a b : ZMod p} {u : ZMod p → ZMod p} :
    ((Function.Bijective fun x => u (x + b) + a) ∨ ∃ j, ∀ x, u (x + b) + a = j) ↔
      Function.Bijective u ∨ ∃ j, ∀ x, u x = j := by
  refine or_congr ?_ ⟨fun ⟨j, h⟩ => ⟨j - a, fun x => ?_⟩, fun ⟨j, h⟩ => ⟨j + a, fun x => by rw [h]⟩⟩
  · exact (EquivLike.comp_bijective (u ∘ Equiv.addRight b) (Equiv.addRight a)).trans
      (EquivLike.bijective_comp (Equiv.addRight b) u)
  · rw [← h (x - b), sub_add_cancel, add_sub_cancel_right]

private theorem w207203 (p : ℕ) [Fact p.Prime] (D : Derivation R A A) (v : A) :
    ∃ c, D^[p] (v ^ p) = p.factorial • D v ^ p + p • (v ^ (p - 1) * D^[p] v) + p ^ 2 • c := by
  classical
  let : AddAction (ZMod p × ZMod p) (ZMod p → ZMod p) :=
    { vadd := fun g u x => u (x + g.2) + g.1
      zero_vadd := fun u => funext fun x => by
        change u (x + (0 : ZMod p × ZMod p).2) + (0 : ZMod p × ZMod p).1 = u x
        simp
      add_vadd := fun g h u => funext fun x => by
        change u (x + (g + h).2) + (g + h).1 = u (x + g.2 + h.2) + h.1 + g.1
        rw [Prod.fst_add, Prod.snd_add, add_assoc x, add_assoc, add_comm g.1] }
  set T : (ZMod p → ZMod p) → A := fun u => ∏ i, D^[#{x | u x = i}] v with hT
  have hsum : D^[p] (v ^ p) = ∑ u, T u := by
    have := w784458 D p fun _ : ZMod p => v
    rw [prod_const, card_univ, ZMod.card] at this
    rw [this]
    refine Fintype.sum_equiv ((ZMod.finEquiv p).toEquiv.arrowCongr (Equiv.refl _)) _ _
      fun w => prod_congr rfl fun i _ => ?_
    congr 1
    exact card_equiv (ZMod.finEquiv p).toEquiv fun k => by simp
  have w836543 : ∀ (g : ZMod p × ZMod p) u, T (g +ᵥ u) = T u := fun g u => by
    have hc : ∀ i, #{x | u (x + g.2) + g.1 = i} = #{x | u x = i - g.1} := fun i =>
      card_equiv (Equiv.addRight g.2) fun x => by simp [eq_sub_iff_add_eq]
    change ∏ i, D^[#{x | u (x + g.2) + g.1 = i}] v = _
    simp_rw [hc]
    exact (Equiv.subRight g.1).prod_comp fun i => D^[#{x | u x = i}] v
  obtain ⟨c, hc⟩ := w471642 (G := ZMod p × ZMod p)
    (fun u => if Function.Bijective u ∨ ∃ j, ∀ x, u x = j then 0 else T u)
    (fun g u => by
      simp only [w836543]
      exact if_congr w599373 rfl rfl)
    (fun g u h => by
      by_cases hg : g = 0
      · exact Or.inl hg
      · exact Or.inr (ite_eq_left (w631847 (fun x => congrFun h x) hg)))
  have hbij : ∑ u ∈ univ.filter (fun u : ZMod p → ZMod p => Function.Bijective u), T u =
      p.factorial • D v ^ p := by
    have w857782 : ∀ u ∈ univ.filter (fun u : ZMod p → ZMod p => Function.Bijective u),
        T u = D v ^ p := by
      intro u hu
      have hu : Function.Bijective u := (mem_filter.1 hu).2
      have h1 : ∀ i, #{x | u x = i} = 1 := fun i => by
        obtain ⟨x, hx⟩ := hu.2 i
        rw [card_eq_one]
        refine ⟨x, ?_⟩
        ext y
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun hy => hu.1 (hy.trans hx.symm), fun hy => hy ▸ hx⟩
      simp [hT, h1, ZMod.card]
    have hcard : #(univ.filter fun u : ZMod p → ZMod p => Function.Bijective u) =
        p.factorial := by
      rw [← Fintype.card_subtype]
      calc Fintype.card {u : ZMod p → ZMod p // Function.Bijective u}
          = Fintype.card (Equiv.Perm (ZMod p)) := Fintype.card_congr
            { toFun := fun u => Equiv.ofBijective u.1 u.2
              invFun := fun σ => ⟨σ, σ.bijective⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => Equiv.ext fun _ => rfl }
        _ = p.factorial := by rw [Fintype.card_perm, ZMod.card]
    rw [sum_congr rfl w857782, sum_const, hcard]
  have hconst : ∑ u ∈ univ.filter (fun u : ZMod p → ZMod p => ∃ j, ∀ x, u x = j), T u =
      p • (v ^ (p - 1) * D^[p] v) := by
    have himage : univ.filter (fun u : ZMod p → ZMod p => ∃ j, ∀ x, u x = j) =
        univ.image fun j _ => j := by
      ext u
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, funext fun x => (hj x).symm⟩,
        fun ⟨j, hj⟩ => ⟨j, fun x => hj ▸ rfl⟩⟩
    have w220495 : ∀ j : ZMod p, T (fun _ => j) = v ^ (p - 1) * D^[p] v := by
      intro j
      have w810971 : ∀ i, #{x : ZMod p | j = i} = if i = j then p else 0 := by
        intro i
        split_ifs with h
        · subst h
          simp [ZMod.card]
        · simp [Ne.symm h]
      have w220781 : ∀ i ∈ univ \ {j}, D^[if i = j then p else 0] v = v := fun i hi => by
        rw [ite_eq_right (by simpa using hi), Function.iterate_zero, id]
      simp only [hT, w810971]
      rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j), ite_eq_left rfl,
        prod_congr rfl w220781,
        prod_const, card_univ_sdiff, card_singleton, ZMod.card, mul_comm]
    rw [himage, sum_image fun j _ k _ h => congrFun h 0]
    simp [w220495, ZMod.card]
  have hdisj : Disjoint (univ.filter fun u : ZMod p → ZMod p => Function.Bijective u)
      (univ.filter fun u => ∃ j, ∀ x, u x = j) :=
    disjoint_filter.2 fun u _ hu ⟨j, hj⟩ => zero_ne_one (hu.1 ((hj 0).trans (hj 1).symm))
  refine ⟨c, ?_⟩
  rw [hsum, ← sum_filter_add_sum_filter_not univ
    (fun u : ZMod p → ZMod p => Function.Bijective u ∨ ∃ j, ∀ x, u x = j), filter_or,
    sum_union hdisj, hbij, hconst, sum_filter]
  simp only [ite_not]
  rw [hc, Fintype.card_prod, ZMod.card, sq]

private noncomputable def w239290 : Derivation ℤ (MvPolynomial ℕ ℤ) (MvPolynomial ℕ ℤ) :=
  mkDerivation ℤ fun i => X (i + 1)

private theorem w295898 (p : ℕ) [Fact p.Prime] :
    ∃ c, w239290^[p - 1] (X 0 ^ (p - 1) * X 1) =
      X 0 ^ (p - 1) * w239290^[p] (X 0) + (p - 1).factorial • X 1 ^ p + p • c := by
  have hp : p.Prime := Fact.out
  have hX : w239290 (X 0) = X 1 := mkDerivation_X ℤ _ 0
  obtain ⟨c, hc⟩ := w207203 p w239290 (X 0)
  refine ⟨c, smul_right_injective _ hp.ne_zero ?_⟩
  simp only
  rw [← hX, ← w011531 _ hp.pos, hc, smul_add, smul_add, smul_smul, smul_smul,
    Nat.mul_factorial_pred hp.ne_zero, ← sq]
  abel

private theorem w253158 {K : Type*} [CommRing K] [Algebra R K]
    (D : Derivation R K K) (v : K) (n : ℕ) (q : MvPolynomial ℕ ℤ) :
    eval₂Hom (Int.castRingHom K) (fun i => D^[i] v) (w239290^[n] q) =
      D^[n] (eval₂Hom (Int.castRingHom K) (fun i => D^[i] v) q) := by
  refine Function.Semiconj.iterate_right (fun q => ?_) n q
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp only [map_add, hq, hr]
  | mul_X q i hq =>
    have hX : w239290 (X i) = X (i + 1) := mkDerivation_X ℤ _ i
    simp only [Derivation.leibniz, hX, map_add, map_mul, smul_eq_mul, eval₂Hom_X', hq,
      Function.iterate_succ_apply']

theorem w858871 : w236795 := by
  intro p hp R K _ _ _ _ D v
  obtain ⟨c, hc⟩ := w295898 p
  have := congrArg (eval₂Hom (Int.castRingHom K) fun i => D^[i] v) hc
  simp only [map_add, map_mul, map_pow, map_nsmul, w253158, eval₂Hom_X',
    Function.iterate_zero, Function.iterate_one, id] at this
  have hw : ((p - 1).factorial : K) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.wilsons_lemma (p := p))
    rwa [map_natCast, map_neg, map_one] at this
  rw [this, nsmul_eq_mul, nsmul_eq_mul, hw, CharP.cast_eq_zero]
  ring

end w439130.w611278.v160468
