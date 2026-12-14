import P.M41489
import P.M65629
set_option autoImplicit false

namespace w858682.P
end w858682.P
namespace w438756.P
open w858682 w858682.P
variable [v139598]
open MvPolynomial hiding funext
open w955610 E291425 w740347 w456828 w439130.V.w618655 Finset Matrix
noncomputable section
attribute [local irreducible] w456828.w731930
variable {M κ δ k j G m g₁ g : ℕ} {U : ℝ} {D : w886607 M κ δ} {R : w805183 D k j G U} (Γ : w892023 R m g₁ g)
abbrev v191352 := (Σ a : Fin 2, Fin (Γ.r a) × (Fin (M + 1) → Fin (Γ.E + 1 + a + 1))) ⊕ (Fin (M + 1) × Fin (Γ.r 0)) × Option (Fin (Γ.r 1)) ⊕
  Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
abbrev v011509 := Option (Σ a, Fin m → Fin (Γ.r a))
abbrev w772616 := (Fin R.s ⊕ Fin m × Fin (M + 1)) ⊕ v191352 Γ ⊕ v011509 Γ
abbrev w529675 := Fin (Γ.r 1) ⊕ Fin (M + 1) × Fin (Γ.r 0) ⊕ Σ a, (Fin m → Fin (Γ.r a)) × (Fin m → Fin (Γ.r a))
section
variable {A B : Type} [CommRing A] [CommRing B] (u : w772616 Γ → A)
def w996845 (a : Fin 2) (l : Fin (Γ.r a)) (i : Fin m) : A := w001209 (fun μ => u (.inr (.inl (.inl ⟨a, l, μ⟩)))) fun l => u (.inl (.inr (i, l)))
def w734571 (a : Fin 2) (J : Fin m → Fin (Γ.r a)) : A := ∑ T, u (.inr (.inl (.inr (.inr ⟨a, J, T⟩)))) * ∏ i, w996845 Γ u a (T i) i
def w213904 : Option (w529675 Γ) → A
  | none => (∏ w, u (.inr (.inl (.inr (.inl (w, none)))))) * ((∏ a, (of fun i l => w996845 Γ u a l (Γ.em a i)).det *
      (of fun J J' => u (.inr (.inl (.inr (.inr ⟨a, J, J'⟩))))).det) * ∏ o, u (.inr (.inr o)))
  | some (.inl l) => w996845 Γ u 1 l Γ.i₀ - u (.inl (.inr (Γ.i₀, (Γ.w996693 l).1))) * w996845 Γ u 0 (Γ.w996693 l).2 Γ.i₀
  | some (.inr (.inl w)) => u (.inr (.inl (.inr (.inl (w, none))))) * (u (.inl (.inr (Γ.i₀, w.1))) * w996845 Γ u 0 w.2 Γ.i₀) -
      ∑ l, u (.inr (.inl (.inr (.inl (w, some l))))) * w996845 Γ u 1 l Γ.i₀
  | some (.inr (.inr t)) => u (.inr (.inr (some ⟨t.1, t.2.1⟩))) * w734571 Γ u t.1 t.2.2 - u (.inr (.inr (some ⟨t.1, t.2.2⟩))) * w734571 Γ u t.1 t.2.1
theorem w060297 [Algebra ℤ A] (o) : aeval (R := ℤ) u (w213904 Γ X o) = w213904 Γ u o := by
  have p : ∀ a l i, aeval (R := ℤ) u (w996845 Γ X a l i) = w996845 Γ u a l i := fun a l i =>
    (w353784 (aeval u : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom _ _).trans (congrArg₂ w001209 (funext fun _ => aeval_X u _) (funext fun _ => aeval_X u _))
  have d : ∀ {τ : Type} [Fintype τ] [DecidableEq τ] (f : τ → τ → MvPolynomial (w772616 Γ) ℤ), aeval u (of f).det = (of fun i l => aeval u (f i l)).det :=
    fun f => AlgHom.map_det _ _
  rcases o with _ | _ | _ | _ <;> simp only [w213904, w734571, map_mul, map_sub, map_sum, map_prod, aeval_X, p, d]
end
attribute [local irreducible] w654880 w001209 in
theorem w002756 (h : M ≤ m) (h' : g₁ ≤ m) (o) : w654880 12 m (w213904 Γ X o) := by
  have l := Γ.le
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have c : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => w621005 w162210 (w162210 (by have := r a; omega))
  have p : ∀ a l i, w654880 4 m (w996845 Γ X a l i) := fun a l i => w040470 h (by have := a.2; omega) (fun _ => w122501 _) fun _ => w122501 _
  have s : ∀ a J, w654880 7 m (w734571 Γ X a J) := fun a J => w137100 (c a 4) fun T => (w122501 _).mul (w662275 w162210 fun i => p _ _ _)
  rcases o with _ | _ | _ | _ <;> rw [w213904]
  · exact (w654880.mul (j := 9) (w662275 (w245350 w162210 w162210) fun _ => w122501 _) (w654880.mul (w662275 w162210 fun a => (w770866 (w162210 (by have := r a; omega))
      fun _ _ => p _ _ _).mul (w770866 (c a 2) fun _ _ => w122501 _)) (w662275 (w235580 (w056782 fun a => c a 3)) fun _ => w122501 _))).up
  · exact (w654880.v121055 (j := 5) (p _ _ _).up ((w122501 _).mul (p _ _ _))).up
  · exact (((w122501 _).mul ((w122501 _).mul (p _ _ _))).v121055 (w137100 w162210 fun _ => (w122501 _).mul (p _ _ _))).up
  · exact (((w122501 _).mul (s _ _)).v121055 ((w122501 _).mul (s _ _))).up
theorem w059462 {a x : ℕ} (h : a ≤ 9 * x + 999) : T a x ≤ W x := (w746912 a x).trans (w249048
  ((show a + x + 4 ≤ 10 * (x + 200) by omega).trans (w161764 (v274435 (j := 0) (m := x) v356603 v356603))) 1)
theorem w555204 {x y : ℕ} (h : x ≤ y) : W x ≤ W y := w249048 (w459084 le_rfl h) 1
theorem w567125 (x : ℕ) : x ≤ W x := (w433651 0 x).trans (w059462 zero_le)
theorem v578396 {h e s t k w m U V : ℝ} (e0 : 0 < e) (l : m ≤ e) (w579066 : 0 ≤ w * U) (q : e * h ≤ (s + 1) * e * (s * (k * U)) + m * (w * U) +
    e * ((s + t) * (k * U) + V)) : h ≤ ((s + 1) * s * k + w + (s + t) * k) * U + V :=
  le_of_mul_le_mul_left (by nlinarith [mul_le_mul_of_nonneg_right l w579066]) e0

attribute [local irreducible] W w456828.T w001209 v818239 in
set_option maxHeartbeats 1600000 in
theorem w965560 : w773204 := fun w754048 gen w822199 w710418 M κ δ D k G ok k' j m G₀ U w219224 w766485 w874362 w586492 g1 w383021 low R => by
  have w702372 := ok.le
  have l1 := R.le
  have w079641 := (w433651 50 j).trans w874362
  have two := D.two
  obtain ⟨Γ⟩ := gen M κ δ k' j G₀ U D R (by omega) w766485 m w874362 (w754048 M κ δ k' j G₀ U D R (by omega) w766485)
  obtain ⟨nil, snoc⟩ := w822199 M κ δ k' j G₀ U D R (by omega) w766485 (W (W m)) w586492
  have w166225 := Γ.le.trans w874362
  have r : ∀ a, Γ.r a ≤ m := Fin.forall_fin_two.2 ⟨by omega, by omega⟩
  have cf : ∀ a n, Fintype.card (Fin m → Fin (Γ.r a)) ≤ T (n + 2) m := fun a n => w621005 w162210 (w162210 (by have := r a; omega))
  have wl : ∀ a n, k' ≤ n → Γ.w a ≤ T 2 n := fun a n h => (Γ.w858843 a).trans (v274435 v356603 ((add_assoc _ _ _).trans_le (w490915 v356603 v356603)))
  obtain ⟨c, φ, H⟩ := w710418 Γ.L _ _ (v191352 Γ) (v011509 Γ) (w529675 Γ) (Fin 2) _ (fun a => Fin m → Fin (Γ.r a)) Γ.n (T (9 * m + 120) m) (δ ^ m) Γ.w385141 Γ.v
    (w899098 R m ∘ Γ.S) (Sum.elim (fun t => Γ.c t.1 t.2.1 t.2.2) (Sum.elim (fun t => Γ.d t.1 t.2) fun t => Γ.C t.1 t.2.1 t.2.2)) Γ.p (w213904 Γ X)
    (fun a J => some ⟨a, J⟩) none (fun a => v512875 R (Γ.w a) m X) R.b ok.deg Γ.w074208 Γ.w002935
    (w161764 (w490915 (j := 8) (w490915 (w490915 (w794073 (w056782 fun a => w245350 (w162210 (by have := r a; omega)) (w621005 w162210 (w162210 (by have := a.2; omega))))
      (w794073 (w245350 (w245350 w162210 w162210) (w235580 w162210)) (w056782 fun a => w245350 (cf a 0) (cf a 0)))) (w235580 (w056782 fun a => cf a 2))) (w224864 v356603 v356603))
      ((Fin.sum_univ_two _).trans_le (w490915 (w490915 (cf 0 4) (w245350 (w235580 w162210) (w621005 w162210 w162210))) (w490915 (cf 1 4) (w245350 (w235580 w162210) (w621005 w162210 w162210)))))))
    (pow_pos (by omega) m) (Sum.rec (fun _ => Γ.deg.1 _ _ _) (Sum.rec (fun _ => Γ.deg.2.1 _ _) fun _ => Γ.deg.2.2.1 _ _ _)) Γ.deg.2.2.2
    (fun o => (w002756 Γ (by omega) w874362 o).up) (fun a o => (w191064 R (by omega) (by omega) le_rfl le_rfl (w161764 (wl a m (by omega))) o).up)
    (fun o => by
      rw [w060297]
      rcases o with _ | l | w | t <;> simp only [w213904, w734571, w996845, Sum.elim_inl, Sum.elim_inr, ← Γ.hP, sub_eq_zero]
      exacts [iff_of_false (mul_ne_zero (prod_ne_zero_iff.2 fun w _ => (Γ.hd w).1) (mul_ne_zero (prod_ne_zero_iff.2 fun a _ =>
        mul_ne_zero (Γ.ind a) (Γ.det a)) (prod_ne_zero_iff.2 fun o _ => Γ.ne o))) fun h => h rfl, iff_of_true (Γ.w829616 l) nofun,
        iff_of_true (Γ.hd w).2 nofun, iff_of_true (Γ.prop _ _ _) nofun]) (Γ.ne none) fun a J => by
      rw [funext (w042313 R (Γ.w a) m Γ.v)]; exact Γ.reg a J
  obtain ⟨u, hu⟩ : ∃ u : (Fin m → Fin (M + 1) → v641076) → w772616 Γ → w687479, ∀ z, u z =
    Sum.elim (fun l => ((Sum.elim R.b z.uncurry l : v641076) : w687479)) (Sum.elim c (φ z.uncurry)) := ⟨_, fun _ => rfl⟩
  replace H := fun (z : Fin m → Fin (M + 1) → v641076) (h : ∀ i, (fun l => (z i l : w687479)) ∈ D.P (W (W m)) ∧ z i (R.e 0) = 1 ∧
      eval (fun l => (z i l : w687479)) R.Δ ≠ 0) => H z.uncurry (u z) (hu z) (by
    convert Γ.spec (fun i l => z i l) fun i => ⟨(h i).1.2.1, congrArg Subtype.val (h i).2.1, (h i).2.2⟩ using 1
    rw [hu]; exact funext (Sum.rec (fun _ => rfl) fun _ => rfl))
  simp only [w060297, w042313] at H
  have w456038 : (1 : ℝ) ≤ k' := Nat.one_le_cast.2 (by omega)
  have hb : ∀ i, v818239 ![1, (R.b i : w687479)] ≤ k' * U := fun i => by
    rw [show ![1, (R.b i : w687479)] = algebraMap v641076 w687479 ∘ ![1, R.b i] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩), C.w816299.w466653]
    exact R.low i
  have w293545 : δ ^ m * 1 ≤ W (W m) := ((mul_one _).trans_le ((w560616 2 0 ((Le.v570375 v356603).pow (Le.v570375 v356603)) le_rfl).trans
    (w059462 (x := m) (by omega)))).trans (w567125 _)
  have lw : ∀ x ∈ D.P 1, v818239 x ≤ U := fun x h => one_mulVec x ▸ low x h
  have ww : W (T 9 (T (9 * m + 120) m)) ≤ W (W m) := w555204 ((w938509 le_rfl).trans (w059462 (by omega)))
  have H2 := fun z h (e : ¬ w536890 (W (W m)) (Sum.elim R.b (Function.uncurry z) ∘ w899098 R m)) => (H z h).2 (k' * U)
    (one_le_mul_of_one_le_of_one_le w456038 w383021)
    (fun ⟨Q, a, b, d⟩ => e (B.w472507.w876644 Γ.S Γ.S.injective (fun _ => rfl) ⟨Q, a, C.w193593.w180293 ww b, d⟩)) (by
      rw [hu]
      refine Sum.rec hb fun p => le_trans ?_ (((v514832.w569644 _ ![R.e 0, p.2]).trans (lw _ (D.v034485 (le_trans (Nat.mul_pos (pow_pos (by omega) m) one_pos) w293545) (h p.1).1))).trans
        (le_mul_of_one_le_left (by linarith) w456038))
      exact le_of_eq (congrArg v818239 (funext (Fin.forall_fin_two.2 ⟨congrArg Subtype.val (h p.1).2.1.symm, rfl⟩))))
  have w669737 : ∀ l < m, ∀ x, w113447 R (W (W m)) l x → ∃ H, D.w932892 (W (W (W m))) H ∧ ∀ z ∈ D.P (W (W (W m))), eval z H ≠ 0 → w113447 R (W (W m)) (l + 1) (Fin.snoc x z) :=
    fun l q x h => (snoc l x h).imp fun H a => ⟨⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans ((w938509 (k := 2) (by
      have := (w567125 m).trans (w567125 _)
      exact w490915 (w490915 v356603 v356603) (v274435 v356603 v356603))).trans (w059462 (by omega))), b.2⟩⟩, fun z h => a.2 z (D.v034485 (w567125 _) h)⟩
  obtain ⟨_, _, z₀, h₀, e₀⟩ : ∃ x, w113447 R (W (W m)) m x := Nat.le_induction (P := fun l _ => l ≤ m → ∃ x, w113447 R (W (W m)) l x)
    (fun _ => ⟨_, nil⟩) (fun l _ i q => (i (by omega)).elim fun x h => (w669737 l q x h).elim fun H a =>
      (ok.dense H ⟨a.1.1, a.1.2.imp fun e b => ⟨b.1.trans g1, b.2⟩⟩).elim fun z b => ⟨_, a.2 z (D.v034485 g1 b.1) b.2⟩) m m.zero_le le_rfl
  replace h₀ := fun i => (h₀ i).2.2
  have n₀ := (H2 z₀ h₀ e₀).1
  simp only [w213904, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n₀
  obtain ⟨P, hP⟩ : ∃ P : ∀ a, Fin (Γ.r a) → w387038 M w687479, ∀ a l, P a l = C.w676138 fun μ => c (.inl ⟨a, l, μ⟩) := ⟨_, fun _ _ => rfl⟩
  have hom : ∀ a l, (P a l).IsHomogeneous (Γ.E + 1 + a) := fun a l => hP a l ▸ w957142 _
  have ev : ∀ z a l i, w996845 Γ (u z) a l i = aeval (fun l => (z i l : w687479)) (P a l) := fun z a l i => by rw [hP, w927671, hu]; rfl
  have w916319 : ∀ z t, u z (.inr (.inl t)) = c t := fun z t => by rw [hu]; rfl
  have w093729 : ∀ z t, u z (.inl (.inr t)) = z t.1 t.2 := fun z t => by rw [hu]; rfl
  have hx : ∀ i l, (X i * P 0 l).IsHomogeneous (Γ.E + 1 + 1) := fun i l => by
    rw [mul_comm]
    exact (hom 0 l).mul (isHomogeneous_X w687479 i)
  have w684590 : ∀ Q : w387038 M w687479, Q.IsHomogeneous (Γ.E + 1 + 1) → ∀ o, (∀ y : Fin (M + 1) → v641076, w213904 Γ (u fun _ => y) (some o) =
      aeval (fun l => (y l : w687479)) Q) → Q ∈ D.I := fun Q q o h => by_contra fun n => by
    obtain ⟨d0, e, d1, d2⟩ := R.off
    obtain ⟨x, a, b⟩ := ok.dense (Q * (R.Δ * X (R.e 0))) ⟨fun t => (D.prime.mem_or_mem t).elim n fun t => (D.prime.mem_or_mem t).elim d0
      fun t => X_ne_zero _ (R.ind (X 0) (by rwa [rename_X])), _, le_trans ((w490915 (j := 0) v356603 v356603).trans ((w059462 (x := m) (by omega)).trans
        ((w567125 _).trans (w567125 _)))) g1, q.mul (d2.mul (isHomogeneous_X _ _))⟩
    simp only [map_mul, eval_X, mul_ne_zero_iff] at b
    obtain ⟨y, w223984, y2, w501625⟩ := w788392 a b.2.2
    rw [w501625, v035323.w615984 q, v035323.w615984 d2] at b
    exact right_ne_zero_of_mul b.1 ((h y).symm.trans ((H _ fun _ => ⟨D.v034485 ((w567125 _).trans g1) y2, w223984, right_ne_zero_of_mul b.2.1⟩).1 o))
  refine ⟨⟨⟨Γ.E, Γ.r, P, hom, fun a => Fintype.linearIndependent_iff.2 fun t e => congrFun (eq_zero_of_mulVec_eq_zero (n₀.2.1 a).1
    (funext fun i => ?_)), le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => Submodule.subset_span ⟨Γ.w996693 l,
      (Ideal.Quotient.eq.2 (w684590 _ ((hom 1 l).sub (hx _ _)) (.inl l) fun y => by
        simp only [w213904, ev, w093729, map_sub, map_mul, aeval_X])).symm⟩)) (Submodule.span_le.2 (Set.range_subset_iff.2 fun w => ?_)), Γ.pos⟩,
    Γ.le, fun a => of fun J J' => c (.inr (.inr ⟨a, J, J'⟩)), fun a => by simpa only [w916319] using (n₀.2.1 a).2, w113447 R (W (W m)), nil,
    fun l x t t0 ⟨s, z, h, e⟩ => ⟨fun i => t i * s i, z, fun i => ⟨mul_ne_zero (t0 i) (h i).1, by rw [mul_smul, ← (h i).2.1], (h i).2.2⟩, e⟩,
    w669737, fun x ⟨s, z, h, e⟩ a => ?_⟩⟩
  · have : aeval (fun l => (z₀ (Γ.em a i) l : w687479)) (∑ l, t l • P a l) = 0 := (h₀ _).1.2.1 (Ideal.Quotient.eq_zero_iff_mem.1
      ((map_sum (Ideal.Quotient.mkₐ w687479 D.I) _ _).trans e))
    simpa only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, of_apply, ev, mul_comm, Pi.zero_apply] using this
  · have := Ideal.Quotient.eq.2 (w684590 (c (.inr (.inl (w, none))) • (X w.1 * P 0 w.2) - ∑ l, c (.inr (.inl (w, some l))) • P 1 l)
      ((homogeneousSubmodule _ w687479 _).sub_mem (Submodule.smul_mem _ _ (hx _ _)) (Submodule.sum_mem _ fun l _ =>
        Submodule.smul_mem _ _ (hom 1 l))) (.inr (.inl w)) fun y => by
          simp only [w213904, ev, w093729, w916319, map_sub, map_mul, map_sum, map_smul, smul_eq_mul, aeval_X])
    refine (Submodule.smul_mem_iff _ ((w916319 z₀ _).symm.trans_ne (n₀.1 w))).1 ?_
    rw [show c (.inr (.inl (w, none))) • Ideal.Quotient.mk D.I (X w.1 * P 0 w.2) = ∑ l, c (.inr (.inl (w, some l))) •
      Ideal.Quotient.mk D.I (P 1 l) from this.trans (map_sum (Ideal.Quotient.mkₐ w687479 D.I) _ _)]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have h' := fun i => (h i).2.2
  obtain ⟨n, q⟩ := H2 z h' e
  simp only [w213904, mul_ne_zero_iff, prod_ne_zero_iff, mem_univ, forall_const] at n
  replace q := q a fun O b => by
    choose l p using fun i => w754381 O (z i)
    refine ⟨∏ i, X (.inr (i, l i)) ^ Γ.w a, (w835973 R O _ _ _).trans ?_⟩
    rw [max_eq_left (show w874281 O (Sum.elim R.b z.uncurry ∘ .inl) ≤ 1 from Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (b i)),
      one_pow, one_mul, map_prod, map_prod, ← prod_pow]
    exact prod_congr rfl fun i _ => (congrArg (· ^ _) (w455305 R ok (h' i).1 O b m)).trans (by rw [p, map_pow, aeval_X, map_pow, pow_right_comm]; rfl)
  obtain ⟨t, ht⟩ : ∃ t : w687479, (of fun J J' => c (.inr (.inr ⟨a, J, J'⟩))) *ᵥ w401430 (P a) x = t • fun J => u z (.inr (.inr (some ⟨a, J⟩))) := by
    rcases isEmpty_or_nonempty (Fin m → Fin (Γ.r a)) with _ | ⟨⟨J₀⟩⟩
    · exact ⟨0, Subsingleton.elim _ _⟩
    refine ⟨(∏ i, s i ^ (Γ.E + 1 + a)) * (w734571 Γ (u z) a J₀ / u z (.inr (.inr (some ⟨a, J₀⟩)))), funext fun J => ?_⟩
    have w674330 : u z (.inr (.inr (some ⟨a, J₀⟩))) * w734571 Γ (u z) a J = u z (.inr (.inr (some ⟨a, J⟩))) * w734571 Γ (u z) a J₀ :=
      sub_eq_zero.1 ((H z h').1 (.inr (.inr ⟨a, J₀, J⟩)))
    show _ = _ * _ * u z (.inr (.inr (some ⟨a, J⟩)))
    rw [mul_assoc, div_mul_eq_mul_div, mul_comm (w734571 Γ _ a J₀), ← w674330, mul_div_cancel_left₀ _ (n.2.2 _), w734571, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_left_comm, w916319, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [ev, (h i).2.1]; exact v035323.w615984 (hom a _) _ _)
  have w747348 : v818239 (v512875 R (Γ.w a) m (u z ∘ .inl)) ≤ (R.s + 1) * (δ ^ m : ℕ) * (R.s * (k' * U)) + m * (Γ.w a * U) := by
    rw [hu]
    refine (w359426 (fun o : Option (Fin R.s) => o.elim 1 (fun i => (R.b i : w687479)) ^ ((R.s + 1) * δ ^ m)) fun J : Fin m → Fin (M + 1) =>
      ∏ i, (fun x l => w001209 ((fun i => (R.b i : w687479)) ∘ R.f l) x)^[m] (fun l => (z i l : w687479)) (J i) ^ Γ.w a).trans (add_le_add ?_
        ((w639209 m fun i l => (fun x l => w001209 ((fun i => (R.b i : w687479)) ∘ R.f l) x)^[m] (fun l => (z i l : w687479)) l ^ Γ.w a).trans
          ((sum_le_card_nsmul _ _ (Γ.w a * U) fun i _ => ?_).trans_eq (by rw [card_fin, nsmul_eq_mul]))))
    · rw [w956927, Nat.cast_mul, Nat.cast_succ]
      exact mul_le_mul_of_nonneg_left ((w863450 _).trans ((sum_le_card_nsmul _ _ _ fun i _ => hb i).trans_eq
        (by rw [card_fin, nsmul_eq_mul]))) (by positivity)
    · obtain ⟨t, y, p, e⟩ := w555167 R ok m 1 (D.v034485 w293545 (h' i).1)
      rw [w956927, e]
      exact mul_le_mul_of_nonneg_left ((w211869 t y).trans (lw y p)) (Nat.cast_nonneg _)
  rw [Fintype.card_fin] at q
  refine (congrArg v818239 ht).trans_le ((w211869 _ _).trans (le_trans (le_of_eq (congrArg v818239 (funext fun J => congrFun (hu z) _))) ((v578396 (Nat.cast_pos.2 (pow_pos
    (by omega) m)) (Nat.cast_le.2 (Nat.lt_pow_self two).le) (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (q.trans (add_le_add w747348 le_rfl))).trans
      (add_le_add (mul_le_mul_of_nonneg_right ?_ (by linarith)) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ww) (zero_le_one.trans v139598.one))))))
  exact_mod_cast (w490915 (j := 6) (w161764 (w490915 (v274435 (v274435 v356603 v356603) v356603) (wl a k' le_rfl))) (v274435 v356603 v356603) :
    (R.s + 1) * R.s * k' + Γ.w a + (R.s + 1) * k' ≤ T 7 k')

end
end w438756.P
