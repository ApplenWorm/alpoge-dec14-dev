import P.M57436

set_option autoImplicit false
noncomputable section
namespace w581521.N
open Polynomial w810138.w250134
variable {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] {j : R →+* L} {π : R} {O W : ValuationSubring L}

def w206705 (K : Type) [Field K] [Algebra K L] (j : R →+* L) (O : ValuationSubring L) (a : L) : Prop :=
  ∀ g : L ≃ₐ[K] L, w231743 j O g → g a = a
def w862183 (K : Type) [Field K] [Algebra K L] (j : R →+* L) (W : ValuationSubring L) : Subring L :=
  ⨅ O : {O // w385834 j W O}, O.1.toSubring ⊓ ⨅ g : {g : L ≃ₐ[K] L // w231743 j O.1 g}, (g.1 : L →+* L).eqLocus (RingHom.id L)
theorem w741421 {b : L} : b ∈ w862183 K j W ↔ ∀ O, w385834 j W O → b ∈ O ∧ w206705 K j O b := by
  simp only [w862183, Subring.mem_iInf, Subring.mem_inf, Subtype.forall]
  rfl
theorem w844177 (h : ∀ x, j x ∈ O) {a : L} (i : j.IsIntegralElem a) : O.valuation a ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((w912447 j).1 i O h)
theorem w630896 {a b : L} (h : O.valuation (a - b) < 1) (e : O.valuation b = 1) : O.valuation a = 1 := by
  rw [← sub_add_cancel a b, O.valuation.map_add_eq_of_lt_right (e ▸ h), e]
theorem w856118.v509008 (hW : ∀ x, j x ∈ W) {b : L} (h : w856118 j W b) : b ∈ W :=
  let ⟨_, _, u, i⟩ := h
  w616424 u ((w912447 j).1 i W hW)
theorem w231743.lo (hW : ∀ x, j x ∈ W) {g : L →+* L} (h : w231743 j W g) {b : L} (l : w856118 j W b) : W.valuation (g b - b) < 1 := by
  obtain ⟨a, i, u, i'⟩ := l
  suffices W.valuation (g a * (g b - b)) < 1 by rwa [map_mul, w630896 (h a i) u, one_mul] at this
  rw [show g a * (g b - b) = g (a * b) - a * b - (g a - a) * b by rw [map_mul]; ring]
  exact W.valuation.map_sub_lt (h _ i') (by
    rw [map_mul]; exact mul_lt_one_of_lt_of_le (h a i) ((W.valuation_le_one_iff _).2 (w856118.v509008 hW ⟨a, i, u, i'⟩)))

variable [Algebra.IsAlgebraic K L] [CharZero K] [IsAlgClosed L]

theorem w851289 (hK : ∀ x, j x ∈ Set.range (algebraMap K L)) (h : ∀ x, j x ∈ O) (κ : L →+* L) (hκ : ∀ x, κ (j x) ∈ O)
    (e : ∀ b ∈ Set.range (algebraMap K L), j.IsIntegralElem b → O.valuation (κ b - b) < 1) :
    ∃ g : L ≃ₐ[K] L, w231743 j O fun a => κ (g a) := by
  have m : ∀ κ : L →+* L, (∀ x, κ (j x) ∈ O) → ∀ a : IC (Set.range j), κ a ∈ O := fun κ h a =>
    (w912447 j).1 ((w563759 j).1 a.2) (O.comap κ) h
  have r : ∀ a b : O, IsLocalRing.residue O a = IsLocalRing.residue O b ↔ O.valuation (a - b) < 1 := fun a b =>
    Ideal.Quotient.eq.trans (O.valuation_lt_one_iff _)
  obtain ⟨g, hg⟩ := w588012 (K := K) (A := IC (Set.range j)) (fun g a ha => w521119.2 fun V hV =>
      w521119.1 ha (V.comap (g : L →+* L)) (Set.forall_mem_range.2 fun x => by
        obtain ⟨k, e⟩ := hK x
        rw [ValuationSubring.mem_comap, RingHom.coe_coe, ← e, g.commutes, e]
        exact hV _ ⟨x, rfl⟩))
    ((IsLocalRing.residue O).comp ((κ.comp (Subring.subtype _)).codRestrict O (m κ hκ)))
    ((IsLocalRing.residue O).comp ((Subring.subtype _).codRestrict O (m (.id L) h))) fun b hb =>
      (r _ _).2 (e b hb ((w563759 j).1 b.2))
  exact ⟨g, fun a i => (r _ _).1 (hg ⟨a, (w563759 j).2 i⟩).symm⟩

variable [IsDomain R] [UniqueFactorizationMonoid R]

theorem w643478 (hF : w046834 K j) (h : ∀ x, j x ∈ O) (δ : Derivation ℤ L L) (hδ : ∀ x, δ (j x) ∈ O) {η : L}
    (i : j.IsIntegralElem η) (H : ∀ g : L ≃ₐ[K] L, g η ≠ η → O.valuation (g η - η) = 1) : δ η ∈ O := by
  classical
  have := w732734 (K := K) (L := L)
  have ii := Algebra.IsIntegral.isIntegral (R := K) η
  refine w616424 (w := aeval η (derivative (minpoly K η))) ?_ ?_
  · have w097175 := (minpoly.monic ii).map (algebraMap K L)
    rw [← eval_map_algebraMap, ← derivative_map, (IsAlgClosed.splits _).eval_root_derivative w097175
      ((mem_roots w097175.ne_zero).2 (by rw [IsRoot, eval_map_algebraMap, minpoly.aeval])), map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [(nodup_roots (Separable.map (Algebra.IsSeparable.isSeparable K η))).mem_erase_iff, mem_roots w097175.ne_zero, IsRoot,
      eval_map_algebraMap] at hr
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' ii.isAlgebraic hr.2
    exact (O.valuation.map_sub_swap _ _).trans (H g hr.1)
  · rw [w678131 (K := K) δ η, mul_div_cancel₀ _ (w472616 η)]
    refine neg_mem (sum_mem fun k _ => mul_mem ?_ (pow_mem ((w912447 j).1 i O h) _))
    obtain ⟨x, hx⟩ := hF.w298752 ((w563759 j).1 (v616541 (IC (Set.range j))
      (fun g => (w563759 j).2 (hF.w261988 g i)) k))
    exact hx ▸ hδ x

open IntermediateField in
theorem w257543 (hF : w046834 K j) (h : Over j π O) {x : ℕ → R} (hx : ∀ m n, π ∣ x m - x n → m = n) (δ : Derivation ℤ L L)
    (hδ : ∀ x, δ (j x) ∈ O) {β : L} (i : j.IsIntegralElem β) (u : w206705 K j O β) : δ β ∈ O := by
  classical
  have h' := fun x => (h x).1
  have fin := (w046667 (K := K) β)
  have := w196243 (K := K) (L := L)
  have w246440 : ∀ η c : L, j.IsIntegralElem c → ∃ m, ∀ g : L ≃ₐ[K] L, O.valuation (g η - η) = 1 ∨ O.valuation (g c - c) = 1 →
      ¬ O.valuation (g (η + j (x m) * c) - (η + j (x m) * c)) < 1 := fun η c w912599 => by
    have := ((w046667 (K := K) η).prodMk (w046667 c)).range_finite.to_subtype
    obtain ⟨m, hm⟩ := v207764 (fun (p : Set.range fun g : L ≃ₐ[K] L => (g η, g c)) m => (O.valuation (p.1.1 - η) = 1 ∨
        O.valuation (p.1.2 - c) = 1) ∧ O.valuation (p.1.1 - η + j (x m) * (p.1.2 - c)) < 1) (by
      rintro ⟨_, g, rfl⟩ m n ⟨a, b⟩ ⟨-, d⟩
      have w : O.valuation (g c - c) = 1 := a.elim (fun a => (w844177 h' ((hF.w261988 g w912599).sub j w912599)).eq_or_lt.resolve_right
        fun l => b.ne (w630896 (by rw [add_sub_cancel_left, map_mul]; exact w718029 (h.le _) l) a)) id
      have := O.valuation.map_sub_lt b d
      rw [add_sub_add_left_eq_sub, ← sub_mul, map_mul, w, mul_one, ← map_sub] at this
      exact hx m n ((h _).2.1 this))
    exact ⟨m, fun g a l => hm ⟨_, g, rfl⟩ ⟨a, by rwa [map_add, map_mul, hF.v905798, add_sub_add_comm, ← mul_sub] at l⟩⟩
  have un : ∀ {a}, j.IsIntegralElem a → ∀ g : L ≃ₐ[K] L, ¬ O.valuation (g a - a) < 1 → O.valuation (g a - a) = 1 :=
    fun i g => (w844177 h' ((hF.w261988 g i).sub j i)).eq_or_lt.resolve_right
  have fx : ∀ c ∈ K⟮β⟯, ∀ g g' : L ≃ₐ[K] L, g β = g' β → g c = g' c := fun c hc g g' e =>
    (adjoin_simple_le_iff (K := ((g : L →+* L).eqLocusField g').toIntermediateField fun k =>
      (g.commutes k).trans (g'.commutes k).symm)).2 e hc
  have w874362 : ∀ y, j y ∈ K⟮β⟯ := fun y => (hF.mem y).elim fun k e => e ▸ _root_.algebraMap_mem _ k
  have key : ∀ s : Finset L, ∃ η ∈ K⟮β⟯, j.IsIntegralElem η ∧ ∀ g : L ≃ₐ[K] L, g β ∈ s → g β ≠ β →
      O.valuation (g η - η) = 1 := fun s => by
    induction s using Finset.induction with
    | empty => exact ⟨0, zero_mem _, j.isIntegralElem_zero, by simp⟩
    | insert y s _ ih =>
      obtain ⟨η, m, w155595, H⟩ := ih
      obtain ⟨c, w871141, w912599, hc⟩ : ∃ c ∈ K⟮β⟯, j.IsIntegralElem c ∧ ∀ g : L ≃ₐ[K] L, g β = y → g β ≠ β →
          O.valuation (g c - c) = 1 := by
        by_contra! H
        obtain ⟨g, rfl, ne, -⟩ := H 0 (zero_mem _) j.isIntegralElem_zero
        obtain ⟨g', hg⟩ := w851289 (K := K⟮β⟯) (fun y => ⟨⟨_, w874362 y⟩, rfl⟩) h' (g : L →+* L)
          (fun y => (hF.v905798 g y).symm ▸ h' y) (by
            rintro _ ⟨c, rfl⟩ w912599
            obtain ⟨g', e, -, l⟩ := H c c.2 w912599
            exact by_contra fun n => l (fx c c.2 _ _ e ▸ un w912599 g n))
        exact ne ((congrArg g (g'.commutes ⟨β, mem_adjoin_simple_self K β⟩)).symm.trans (u (g * g'.restrictScalars K) hg))
      obtain ⟨n, hn⟩ := w246440 η c w912599
      have i' := w155595.add j ((j.isIntegralElem_map (x := x n)).mul j w912599)
      exact ⟨_, add_mem m (mul_mem (w874362 _) w871141), i', fun g a b => un i' g (hn g
        ((Finset.mem_insert.1 a).symm.imp (H g · b) (hc g · b)))⟩
  obtain ⟨η, m, w155595, H⟩ := key fin.range_finite.toFinset
  replace H := fun g => H g (fin.range_finite.mem_toFinset.2 ⟨g, rfl⟩)
  obtain ⟨n, hn⟩ := w246440 β η w155595
  have i' := i.add j ((j.isIntegralElem_map (x := x n)).mul j w155595)
  have d := w643478 hF h' δ hδ i' fun g ne => un i' g (hn g (.inr (H g fun e => ne
    (fx _ (add_mem (mem_adjoin_simple_self K β) (mul_mem (w874362 _) m)) g 1 e))))
  rw [map_add, δ.leibniz] at d
  exact (add_mem_cancel_right (add_mem (mul_mem (h' _) (w643478 hF h' δ hδ w155595 fun g ne => H g fun e => ne (fx _ m g 1 e)))
    (mul_mem ((w912447 j).1 w155595 O h') (hδ _)))).1 d

theorem w107538 (hF : w046834 K j) (hπ : Prime π) (h : Over j π O) {x : ℕ → R} (hx : ∀ m n, π ∣ x m - x n → m = n)
    (δ : Derivation ℤ L L) (hδ : ∀ x, δ (j x) ∈ O) {b : L} (hb : b ∈ O) (u : w206705 K j O b) : δ b ∈ O := by
  obtain ⟨Q, i, e, i'⟩ := v807956 hF hπ h hb
  have u' : w206705 K j O (Q.eval₂ j b) := fun g hg =>
    w047497 (A := (g : L →+* L).eqLocus (RingHom.id L)) (hF.v905798 g) (u g hg) Q
  have := w257543 hF h hx δ hδ i' fun g hg => by rw [map_mul, u g hg, u' g hg]
  rw [δ.leibniz] at this
  exact w616424 e ((add_mem_cancel_right (mul_mem hb (w257543 hF h hx δ hδ i u'))).1 this)

theorem w195446 (hF : w046834 K j) (hx : ∀ π : R, Prime π → ∃ x : ℕ → R, ∀ m n, π ∣ x m - x n → m = n) {δ : Derivation ℤ L L}
    (hδ : ∀ x, ∃ y, δ (j x) = j y) {b : L} (hb : b ∈ w862183 K j W) : δ b ∈ w862183 K j W := w741421.2 fun O t => by
  obtain ⟨m, u⟩ := w741421.1 hb O t
  obtain ⟨π, hπ, h⟩ := t.1
  exact ⟨w107538 hF hπ h (hx π hπ).choose_spec δ (fun x => (hδ x).elim fun y e => e ▸ (h y).1) m u,
    fun g hg => by rw [← w778900 δ (hF.w107538 δ hδ), u g hg]⟩

theorem w769232 (hF : w046834 K j) (hx : ∀ π : R, Prime π → ∃ x : ℕ → R, ∀ m n, π ∣ x m - x n → m = n) (hW : ∀ x, j x ∈ W)
    {g : L ≃ₐ[K] L} (hg : w231743 j W g) : ∃ 𝔟 : Ideal R, (∀ x ∈ 𝔟, W.valuation (j x) < 1) ∧
      (∀ δ : Derivation ℤ L L, (∀ x, ∃ y, δ (j x) = j y) → ∀ x ∈ 𝔟, ∀ y, δ (j x) = j y → y ∈ 𝔟) ∧
      ∀ η ∈ w862183 K j W, ∀ Q : R[X], Q.eval₂ j (g η - η) = 0 → Q.coeff 0 ∈ 𝔟 := by
  have w874362 : ∀ x, j x ∈ w862183 K j W := fun x => w741421.2 fun O ⟨⟨_, _, h⟩, _⟩ => ⟨(h x).1, fun g _ => hF.v905798 g x⟩
  have w656176 : ∀ b ∈ w862183 K j W, g b ∈ w862183 K j W := fun b hb => w741421.2 fun O ⟨⟨π, hπ, h⟩, t⟩ => by
    obtain ⟨o, e⟩ := w332254 hF h g
    refine (w741421.1 hb _ ⟨⟨π, hπ, o⟩, fun a i l => ?_⟩).imp_right fun u k hk => ?_
    · exact sub_sub_cancel (g a) a ▸ W.valuation.map_sub_lt (t _ (hF.w261988 g i) ((e a).1 l)) (hg a i)
    · simpa using congrArg g (u (g⁻¹ * k * g) fun a i => (e _).2 (by simpa using hk _ (hF.w261988 g i)))
  have lo : ∀ b ∈ w862183 K j W, w856118 j W b := fun b hb => w815428 hF hW fun O t => (w741421.1 hb O t).1
  let 𝔞 : Ideal (w862183 K j W) := Ideal.span (Set.range fun b : w862183 K j W => ⟨g b, w656176 b b.2⟩ - b)
  have w470490 : ∀ {a b : w862183 K j W}, b ∈ 𝔞 → a.1 = b.1 → a ∈ 𝔞 := fun h e => Subtype.ext e ▸ h
  refine ⟨𝔞.comap (j.codRestrict _ w874362), fun x h => ?_, fun δ hδ x h y e => ?_, fun η hη Q e => ?_⟩
  · refine Submodule.span_induction (p := fun c _ => W.valuation c.1 < 1) ?_ (by simp) (fun _ _ _ _ => W.valuation.map_add_lt)
      (fun a c _ l => ?_) h
    · rintro _ ⟨b, rfl⟩
      exact w231743.lo hW (g := g) hg (lo b b.2)
    · exact (map_mul _ _ _).trans_lt (w718029 ((W.valuation_le_one_iff _).2 ((lo a a.2).v509008 hW)) l)
  · refine Ideal.mem_comap.2 <| w470490 (Submodule.span_induction
      (p := fun (c : w862183 K j W) _ => (⟨δ c.1, w195446 hF hx hδ c.2⟩ : w862183 K j W) ∈ 𝔞) ?_ ?_ (fun a c _ _ p q => ?_) (fun a c m p => ?_) h) e.symm
    · rintro _ ⟨b, rfl⟩
      exact Ideal.subset_span ⟨⟨_, w195446 hF hx hδ b.2⟩, Subtype.ext
        ((map_sub δ _ _).trans (by rw [w778900 δ (hF.w107538 δ hδ)]; rfl)).symm⟩
    · exact w470490 𝔞.zero_mem (map_zero δ)
    · exact w470490 (𝔞.add_mem p q) (map_add δ _ _)
    · exact w470490
        (𝔞.add_mem (𝔞.mul_mem_left a p) (Ideal.mul_mem_right ⟨_, w195446 hF hx hδ a.2⟩ _ m)) (δ.leibniz _ _)
  · have := w758821 (j := j) Q (g η - η)
    rw [e, zero_sub, ← neg_eq_iff_eq_neg] at this
    exact Ideal.mem_comap.2 <| w470490 (𝔞.neg_mem (𝔞.mul_mem_left
      ⟨_, w047497 w874362 (sub_mem (w656176 η hη) hη) Q.divX⟩ (Ideal.subset_span ⟨⟨η, hη⟩, rfl⟩))) this.symm

end w581521.N
