import P.M44086
import P.M02019
import P.M30844

set_option autoImplicit false
noncomputable section
namespace w399838.M.w404568
open MvPolynomial w399838.K w060607 w581521 w581521.w397618 w581521.w397618.w534253.w558391 w581521.w243304 w399838.w693945
open w581521.w397618.w534253 hiding X ext
open w581521.v132643.B (w192080 w719578)
variable {T T' : w534253} {m : T.w558391} {m' : T'.w558391} {R R' : ℕ} {F : ℕ → ℕ}
theorem w807417 {σ τ K : Type} [CommRing K] (e : σ ≃ τ) {P : MvPolynomial σ K} (h : v071449 R P) : v071449 R (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective e.surjective μ
    rw [coeff_rename_mapDomain _ e.injective]; exact h.2 d⟩
theorem w249396 (h : v132643 m R) (l : R ≤ R') : v132643 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, P.w377051 h.2.2.2.2.2 l⟩
theorem w657114 {f} (h : v785579 m R f) (l : R ≤ R') : v785579 m R' f :=
  h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => (q.2.2.1 i).imp fun _ => And.imp_left (w172116 · l), q.2.2.2⟩
theorem w545182 (e : Ext m m') (y i) : w594299 m' y i = w594299 m (e.x y) (e.κ i) := (congrArg _ (e.w457948.1 i)).trans ((e.act y).2.2 _)
theorem w621679 (e : Ext m m') (h : w618418 m R) : w618418 m' R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, w911673⟩, h7⟩ := h
  obtain ⟨x, -⟩ := not_forall.1 (mt w766155 T'.w450665.1)
  obtain ⟨c, k, -⟩ := ((m'.w715738 _).1 ⟨x, rfl⟩).1
  obtain ⟨I, n, -⟩ := m'.w729444 x
  have j := w192080 (v169275.P.w689833 I) (.mk0 2 two_ne_zero) x
  rw [map_mul] at n
  nth_rw 1 [e.w457948.2.2.2] at j
  rw [(e.act _).2.2, (e.act x).1, w192080 (v169275.P.w689833 _), ← (e.act x).2.2, ← e.w457948.2.2.2, mul_left_inj' (right_ne_zero_of_mul n), e.n] at j
  replace j := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) ((Nat.cast_pow _ _).trans (j.trans (Nat.cast_pow 2 _).symm)))
  refine ⟨⟨h1, (Fintype.card_congr e.κ).trans_le h2, le_trans (ge_of_eq ((m.w872670.2 _ ((e.w457948.2.2.1 c).1 k)).symm.trans (Eq.trans
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl) (m'.w872670.2 c k)))) h3, e.n.trans_le h4,
    (Nat.eq_of_mul_eq_mul_right T.n.succ_pos (Nat.succ_injective j)).ge.trans h5, ?_⟩, fun I => ?_⟩
  · rintro _ _ _ b q ⟨y, rfl⟩
    obtain ⟨y', z⟩ := w911673 () (w594299 m' y ∘ e.κ.symm) () (b ∘ e.κ.symm) (fun P Q p p' => by
      have := q _ _ (w807417 (e.κ.symm.prodCongr (.refl _)) p) (w807417 (e.κ.symm.prodCongr (.refl _)) p')
      simp only [w399838.ev, eval_rename] at this
      exact this)
      ⟨e.x y, _root_.funext fun i => by simp [w545182 e]⟩
    exact ⟨e.x.symm y', _root_.funext fun i => by simp [w545182 e, z]⟩
  · obtain ⟨P, p, q⟩ := h7 fun b => e.κ (I (b.cast (congrArg (· + 1) e.n.symm)))
    refine ⟨_, w807417 e.κ.symm p, ?_⟩
    rw [e.w457948.2.2.2, q, comp_aeval_apply, aeval_rename]
    exact congrArg (aeval · P) (_root_.funext fun i => by simp [e.w457948.1])
theorem v958399 {D : w063846} {o : w057085 T D} {C : D.v410370} {M} (h : Is o 1 C M m) (c : Fintype.card m.κ ≤ R) : C.r M ≤ R ∧ ∃ a ≤ R,
    ∃ f : m.κ → Fin a → Fin (C.r M), ∀ x, ∃ s ≠ 0, ∀ i, w594299 m x i = s * ∏ k, C.θ M (o.pr x) (f i k) := by
  obtain ⟨a, e, v, -⟩ := h.w644741
  have k : Fintype.card m.κ = C.r M ^ (a + 1) := by simpa using Fintype.card_congr e
  refine ⟨(Nat.le_self_pow a.succ_ne_zero _).trans (k ▸ c), (le_or_gt (C.r M) 1).elim (fun l => ⟨0, R.zero_le, fun _ => Fin.elim0, fun x => ?_⟩)
    fun l => ⟨_, (Nat.lt_pow_self l).le.trans (k ▸ c), e, fun x => (v x).imp fun s q => ?_⟩⟩
  · obtain ⟨j, n⟩ := m.w096560 x
    exact ⟨_, n, fun i => by rw [Fintype.card_le_one_iff.1 (k.trans_le (pow_le_one' l _)) i j, Fin.prod_univ_zero, mul_one]; rfl⟩
  · rw [w701186.w221738] at q
    exact ⟨fun z => let ⟨i, n⟩ := m.w096560 x; n (by rw [q, z, zero_mul]), q⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem w559234 (B : w524132 R) (L : w779333 T T') {e : m.κ → ℕ} {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ}
    {f : m.κ → Fin a → Fin r} {f' : m'.κ → Fin a' → Fin r'} {π : T'.X → Y} (p : ∀ x, π x ∈ U) (w592866 : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y)
    (v : ∀ x, ∃ s ≠ 0, ∀ i, w594299 m (L.l x) i = s * ∏ k, θ (π x) (f i k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, w594299 m' x i = s * ∏ k, θ' (π x) (f' i k))
    (g : w671894 R (w547025 U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R ∧ Fintype.card m'.κ ≤ R ∧ ∀ i, e i ≤ R) :
    w671894 (A 1 R) fun u : Unit × _ => u.2 ∈ v195999 m m' L e := by
  have k : ∀ x t (s : ℂ), s ≠ 0 → ((w165243 e (w594299 m (L.l x))).eval t = 0 ↔ ∑ i, (∏ k, (s • θ (π x)) (f i k)) * t ^ e i = 0) := fun x t s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [w165243, Polynomial.eval_finset_sum, q, Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum, c0, n]
  rw [show (fun u : Unit × _ => u.2 ∈ v195999 m m' L e) = fun u => ∃ p q s, w547025 U θ' θ (p, q) ∧ ¬ s = 0 ∧ (∀ i, u.2 (.inl i) = s * ∏ k, p (f' i k)) ∧
      ∑ i, (∏ k, q (f i k)) * u.2 (.inr ()) ^ e i = 0 from _root_.funext fun u => propext ⟨?_, ?_⟩]
  · generalize w547025 U θ' θ = G at g
    have : w219439 (w407511 B) r 0 := ⟨l.1⟩
    have : w219439 (w407511 B) r' 0 := ⟨l.2.1⟩
    have : w219439 (w407511 B) a 0 := ⟨l.2.2.1⟩
    have : w219439 (w407511 B) a' 0 := ⟨l.2.2.2.1⟩
    have : w219439 (w407511 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2.1⟩
    have : w219439 (w407511 B) (Fintype.card m'.κ) 0 := ⟨l.2.2.2.2.2.1⟩
    have : ∀ i, w219439 (w407511 B) (e i) 0 := fun i => ⟨l.2.2.2.2.2.2 i⟩
    have := (w673381.v376620 (s := w407511 B) g).comp
    exact w078961 B
  · rintro ⟨x, q, z⟩
    obtain ⟨s, n, w⟩ := v' x
    exact ⟨_, _, s, ⟨_, p x, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (congrFun q i).trans (by rw [w, one_smul]), (k x _ 1 one_ne_zero).1 z⟩
  · rintro ⟨_, _, s, ⟨y, b, t', t, n', n, ⟨⟩⟩, s0, q, z⟩
    obtain ⟨x, w⟩ := w592866 y b
    obtain ⟨c, c0, w'⟩ := v' x
    refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0) • x, _root_.funext fun i => (q i).trans (Eq.trans ?_ (w395293 _ x i).symm),
      (k _ _ t n).2 (by rwa [w])⟩
    rw [show T'.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
    simp [Finset.prod_mul_distrib, mul_assoc]
theorem w072863 (w001567 : w660895) (g : w265480 F) (w853816 : w273120 F) (w536605 : w530540 F) (L : w779333 T T') (h : v132643 m' R) (c : Fintype.card m.κ ≤ R)
    (c' : Fintype.card (m'.κ ⊕ Unit) ≤ R) (d : w671894 R fun u : Unit × _ => u.2 ∈ v195999 m m' L fun i => Fintype.equivFin m.κ i) :
    ∃ L' : w779333 T T', L'.l = L.l ∧ L'.b ≤ A 2 (A 9 R) ∧ w046264 m' (F (A 2 (A 1 (A 1 (A 9 R))))) m L' := by
  obtain ⟨ξ, w507285⟩ := (w853816 T' m' R h).2.1
  have B := w641148 (j := 9) h.1
  have w321856 := w511153 m m' L (Fin.val_injective.comp (Fintype.equivFin m.κ).injective) w507285 (fun i => (Fin.is_lt _).le) (v381367 c) (v381367 c') (D := A 1 (A 9 R))
    (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (w369498.iterate 24 ((Nat.le_mul_self _).trans (v032406 _))).trans (w461592 B (k := 25)))
    (((w001567 Unit _ R _ () h.1 (P.v224196 h.1 (k := 0)) c' d).2 _ (Set.mem_insert _ _)).2 (·.elim)).le
  have wt := fun z (q : v869863 (A 1 (A 9 R)) (w594299 m' ξ, z)) => (v783589.w180934 (m'.κ → ℂ) ℂ _ (w641148 (w641148 B)) (v381367 (v381367 (v381367 (by simpa [v811181, v405338.ι] using h.2.1))))
    (P.v224196 (w641148 (w641148 B)) (k := 1)) _ (w544712 (w641148 B) (v381367 (v381367 h.2.1))) () _ _ q).2 (w812993 _).countable
  haveI := (w812993 (R := A 1 (A 9 R)) (w594299 m' ξ)).to_subtype
  obtain ⟨N, W, e⟩ := (Set.Finite.of_injOn (f := fun (W : m.κ → T'.R) i => T'.ev ξ (W i))
    (t := {u | ∀ i, u i ∈ {c | v869863 (A 1 (A 9 R)) (w594299 m' ξ, c)}}) (s := {W | ∃ s, ∀ i, T'.v593690 ((A 9 R + 1) * Fintype.card m.κ) (W i) ∧
    T'.ev ξ (W i) = s * w594299 m (L.l ξ) i ∧ v869863 (A 1 (A 9 R)) (w594299 m' ξ, T'.ev ξ (W i))}) (fun _ ⟨_, q⟩ i => (q i).2.2)
    (fun _ _ _ _ q => _root_.funext fun i => w507285 (congrFun q i)) (Set.Finite.pi' fun _ => w812993 _)).fin_embedding
  choose s w using fun a => e.le ⟨a, rfl⟩
  obtain ⟨_, ⟨i, -⟩, _, q⟩ := w321856 ξ
  obtain ⟨L', l1, w702372, w079641, w166225⟩ := mk m L w507285 (Nat.mul_pos (Nat.succ_pos _) (Fintype.card_pos_iff.2 ⟨i⟩)) W (fun a => ⟨s a, fun i => ⟨(w a i).1, (w a i).2.1⟩⟩)
    fun y => let ⟨_, n, q⟩ := w321856 y; let ⟨a, z⟩ := e.ge q; ⟨a, by rwa [z]⟩
  refine ⟨L', l1, w702372.trans_le (v665522 B (ad (j := 0) B le_rfl (P.v224196 B (k := 1))) (v381367 (v381367 c))), w079641.trans_le (le_trans ?_ ((w857491 (j := 0) (w641148 (w641148 (w641148 B))) (wt _ (q i).2.2).2 (v381367 (v381367 (v381367 (v381367 (v381367 c)))))).trans
    ((w743159 (by omega)).trans (g.le _)))), fun a i => (w166225 a i).elim fun b z => z ▸ (w536605 T' m' _ (w249396 h (v381367 (v381367 (v381367 (v381367 le_rfl))))) _).1 ξ w507285
      (wt _ (w b i).2.2).1⟩
  have := Nat.card_le_card_of_injective (fun a i => (⟨_, (w a i).2.2⟩ : {c | v869863 (A 1 (A 9 R)) (w594299 m' ξ, c)}))
    fun a b z => W.injective (_root_.funext fun i => w507285 (congrArg Subtype.val (congrFun z i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := m.κ), Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
  exact this
theorem w591792 (w570199 : w243304.w254529) (w001567 : w660895) (g : w265480 F) {S : w911996} (nm : w451509 F S) (w853816 : w273120 F) (w536605 : w530540 F) : w233585 (w733626 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 w384715
  obtain ⟨⟨B, -, ⟨p, t, l⟩, ms, -⟩, B₁, -, ⟨p₁, t₁, l₁⟩, ms₁, -⟩ := And.intro I.sz I₁.sz
  obtain ⟨T', m', e, L, can, pr, w499379⟩ := w570199 D _ M T o m p t I.is D₁ _ M₁ T₁ o₁ m₁ p₁ t₁ I₁.is α z w384715
  have u : ∀ R, R ≤ F R := fun R => (v381367 le_rfl).trans (g.le R)
  have ms' := w621679 e ms₁
  obtain ⟨⟨r1, a, a1, f, v⟩, r2, a', a2, f', v'⟩ := And.intro (v958399 I.is (ms.1.2.1.trans (u R))) (v958399 I₁.is (ms₁.1.2.1.trans (u R)))
  obtain ⟨L', l1, w702372, w079641, w166225⟩ := w072863 w001567 g w853816 w536605 L (w249396 ms'.1 (v381367 (u R))) (v381367 (ms.1.2.1.trans (u R))) (Fintype.card_sum.trans_le
    (ad (j := 0) (B.1.trans (u R)) (ms'.1.2.1.trans (u R)) (P.v224196 (B.1.trans (u R)) (k := 1)))) (w559234 (B.1.trans (u R)) L (π := fun x => o₁.pr (e.x x))
      (f' := fun i => f' (e.κ i)) (fun _ => w719578 _) (fun y k => ⟨e.x.symm (o₁.sec y), fun u => by
        rw [(e.act _).1, e.x.apply_symm_apply]; exact ((o₁.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o₁.sc y k).1⟩) (fun x => by simpa only [pr] using v (L.l x))
      (fun x => (v' (e.x x)).imp fun _ => And.imp_right fun q i => (w545182 e x i).trans (q _)) (nm.w779923 _ _ α z _ _ R B₁ B ⟨p₁, t₁, l₁⟩ ⟨p, t, l⟩ s1 s2 ⟨w384715.lie, w384715.w481399, w384715.mem⟩)
      ⟨r1, r2, a1, a2, ms.1.2.1.trans (u R), ms'.1.2.1.trans (u R), fun i => (Fin.is_lt _).le.trans (ms.1.2.1.trans (u R))⟩)
  have k : F (A 2 (A 1 (A 1 (A 9 (A 1 (F R)))))) ≤ w733626 F R := by
    rw [w400815, w400815, w400815, w400815]
    exact (g.mono (w349825 g (n := 2) (by omega) _)).trans (Function.monotone_iterate_of_id_le u (show 4 ≤ 99 by omega) R)
  exact ⟨T', m', e, L', can, ms', ⟨w079641.trans k, fun a i => w657114 (w166225 a i) k⟩, w702372.trans (by rw [w400815, w400815]; exact w620359 g (by omega)), l1 ▸ pr, w499379⟩
theorem w562182 {S : w911996} (h : w233585 F S) : M.w254529 F S := fun D M T o m R I D₁ M₁ T₁ o₁ m₁ α z I₁ s1 s2 w384715 _ =>
  let ⟨T', m', e, L, a, b, c, _, d⟩ := h D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 w384715; ⟨T', m', e, L, a, b, c, d⟩
end w399838.M.w404568
