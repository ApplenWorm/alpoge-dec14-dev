import P.M80438
import P.M36602
import P.M25418
import P.M09462
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.M.w658096
open MvPolynomial Finset w399838.K w581521 w581521.w397618

variable {κ ι μ : Type} [Fintype κ] [Fintype ι] [Fintype μ] {R : ℕ}
def E (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : ℂ := ∑ m, v m * ∏ i, w i ^ e m i
theorem w480123 (e : μ → κ →₀ ℕ) (v : μ → ℂ) (w : κ → ℂ) : eval w (∑ m, monomial (e m) (v m)) = E e v w := by
  simp only [E, map_sum, eval_monomial, Finsupp.prod_pow]
variable {Y : (κ → ℂ) → Prop} {P : ι → ι → MvPolynomial (v405338.ι ℂ ((κ → ℂ) × ℂ)) ℂ}
variable (Y P) in
def w265173 (e : μ → κ →₀ ℕ) (y : κ → ℂ) (l : ι) (v : ι → μ → ℂ) : Prop := (∀ w, Y w → (∃ i, ¬E e (v i) w = 0) ∧
  ∀ i (s : ℂ), s * E e (v l) w = E e (v i) w → E e (v l) w = 0 ∨ ev (w, s) (P i l) = 0) ∧ E e (v l) y = 1
section
variable (w296653 : w879633) (b : w524132 R) (n : Fintype.card κ ≤ R) (d : w671894 R Y) (p : ∀ i l, v071449 R (P i l))
include w296653 b n d p
theorem v560712 : w671894 (A 9 R) fun a : Unit × (κ → ℂ) => Y a.2 ∧ ∀ i l, ∃ t : ℂ, ¬ev (a.2, t) (P i l) = 0 := by
  have := w126738.w975141 w296653 b
  have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨n⟩
  have := (w673381.v376620 (s := w975141 b) d).comp
  have := fun i l => (v921748.v376620 (K := ℂ) (s := w975141 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  exact w946645 (w975141 b) 9
theorem v720774 (n' : Fintype.card ι ≤ R) (n'' : Fintype.card μ ≤ A 1 R) {e : μ → κ →₀ ℕ} (he : ∀ m i, e m i ≤ R) {y : κ → ℂ} (hy : w436018 ℂ (A 12 R) y)
    (l i : ι) : w671894 (A 40 R) fun a : (κ → ℂ) × ℂ => ∃ v, w265173 Y P e y l v ∧ a.2 = E e (v i) a.1 := by
  have := w126738.w975141 w296653 b
  have : w219439 (w975141 b) (Fintype.card κ) 0 := ⟨n⟩
  have : w219439 (w975141 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : w219439 (w975141 b) (Fintype.card μ) 1 := ⟨n''⟩
  have : ∀ m i, w219439 (w975141 b) (e m i) 0 := fun m i => ⟨he m i⟩
  have : w779472 ℂ (w975141 b) y 12 := ⟨hy⟩
  have := (w673381.v376620 (s := w975141 b) d).comp
  have := fun i l => (v921748.v376620 (K := ℂ) (s := w975141 b) (f := fun a : (κ → ℂ) × ℂ => ev a (P i l)) fun _ => ⟨_, p i l, fun _ => rfl⟩).comp
  have := v921748.comp₂ (g := E e) (inferInstance : v921748 ℂ (w975141 b) (fun a : (μ → ℂ) × (κ → ℂ) => ∑ m, a.1 m * ∏ i, a.2 i ^ e m i) _)
  unfold w265173
  exact w946645 (w975141 b) 40
end
theorem w576452 {z : ℂ} (h : w123946 R z) : z ∈ Q := mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective
  (h.imp fun _ h => ⟨h.1, h.2.2.2⟩))
theorem lift {P : MvPolynomial (v405338.ι ℂ ((κ → ℂ) × ℂ)) ℂ} (h : v071449 R P) :
    ∃ P₀ : MvPolynomial ((κ × Unit) ⊕ Unit) Q, ∀ w t, ev (w, t) P = aeval (v749107 w t) P₀ :=
  (w384715 (κ := (κ × Unit) ⊕ Unit) (P := P) fun m => w576452 (h.2 m)).imp fun _ e w t => .trans (congrArg (eval · P) (funext fun i => by
    cases i <;> rfl)) (e (v749107 w t))
theorem v892529 {ξ y w : κ → ℂ} {χ : Finset (κ →₀ ℕ)} {e : μ → κ →₀ ℕ} {l : ι} (p : ∀ i l, v071449 R (P i l))
    (w189535 : ∀ w, Y w ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧ ∀ P : MvPolynomial κ Q, aeval ξ P = 0 → aeval w P = 0)
    (a : Y y) (ay : ∀ i, y i ∈ Q) (h : ∀ i, ∃ t : ℂ, ¬ev (y, t) (P i l) = 0) (c : Y w) (i : ι) :
    {t | ∃ v, w265173 Y P e y l v ∧ t = E e (v i) w}.Countable := by
  obtain ⟨k, w456038, w475049, w303567⟩ := w361913 w
  choose P₀ hP using fun i => lift (p i l)
  choose t ht using h
  have D : ∀ x i, eval x (aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i))) = aeval (v749107 x (t i)) (P₀ i) := fun x i =>
    (comp_aeval_apply _ (aeval x) _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · _) (funext fun i => by cases i <;> simp [v749107])))
  refine w303567.mono ?_
  rintro s ⟨v, ⟨u, u1⟩, hs⟩ V w806917
  rw [hs, ← w480123]
  refine w576462 w189535 (v := fun i => ∑ m, monomial (e m) (v i m)) (P := ∏ i, aeval (Sum.elim (X ·.1) fun _ => C (t i)) (map (algebraMap Q ℂ) (P₀ i)))
    (l := l) (fun w a => by simpa only [w480123] using (u w a).1) (fun x a b z i => ?_) a ay ((w480123 ..).trans u1) (by
      rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => by rw [D, ← hP]; exact ht i) c w456038 w475049 V w806917 i
  rw [map_mul, map_prod, w480123] at z
  rw [w480123, w480123]
  exact v784864 b ((hP i _ _).symm.trans (((u x a).2 i _ (div_mul_cancel₀ _ (right_ne_zero_of_mul z))).resolve_left (right_ne_zero_of_mul z)))
    (D x i ▸ prod_ne_zero_iff.1 (left_ne_zero_of_mul z) i (mem_univ i))

theorem w481035 (w296653 : w879633) (w127315 : w403636) (w022064 : w210990) {F : ℕ → ℕ} (g : w265480 F) (en : w530540 F) : w017648 (w733626 F) := fun T m R m0 ι _ u ξ j w915629 n' w570637 hu nz => by
  classical
  have up : ∀ {R'}, R ≤ R' → v132643 m R' := fun l => ⟨m0.1.trans l, m0.2.1.trans l, m0.2.2.1.trans l, m0.2.2.2.1.trans l, m0.2.2.2.2.1.trans l,
    P.w377051 m0.2.2.2.2.2 l⟩
  obtain ⟨b, n, -, -, -, d⟩ := m0
  have w427540 := fun k => b.trans (w060607.w214441 k R)
  have c1 : ∀ k, v811181 ℂ (m.κ → ℂ) ≤ A k R := fun k => (Fintype.card_congr (Equiv.prodPUnit _)).trans_le (n.trans (w060607.w214441 k R))
  have w337609 : ∀ x (P : MvPolynomial m.κ w340002), T.ev x (aeval m.z P) = aeval (w594299 m x) P := fun x => comp_aeval_apply _ _
  have w189535 : ∀ w, w ∈ Set.range (w594299 m) ↔ (∃ c ∈ m.χ, ∀ i ∈ c.support, w i ≠ 0) ∧
      ∀ P : MvPolynomial m.κ Q, aeval (w594299 m ξ) P = 0 → aeval w P = 0 := fun w =>
    ((exists_congr fun _ => eq_comm).trans (m.w715738 w)).trans (and_congr_right' (forall_congr' fun P => by rw [← w337609, map_eq_zero_iff _ w570637]))
  choose P p1 p2 w042049 using fun i l => (hu i).2.2 l ()
  choose U hU using fun i => (Algebra.adjoin_range_eq_range_aeval w340002 m.z).le ((m.full _).1 (hu i).1)
  replace hU : ∀ x i, T.ev x (u i) = aeval (w594299 m x) (U i) := fun x i => (congrArg _ (hU i).symm).trans (w337609 x _)
  obtain ⟨_, ⟨⟨x₀, rfl⟩, y2⟩, w501625⟩ := (w127315 Unit (m.κ → ℂ) _ (w427540 9) (Nat.zero_le _) (c1 9) _ (v560712 w296653 b n d p1) () () _ ⟨⟨ξ, rfl⟩, w042049⟩).1
  rw [w060607.w400815] at w501625
  have w822701 := w022064.1 Unit (m.κ → ℂ) _ (w427540 _) (Nat.zero_le _) (c1 _) () _ (fun i => Empty.elim i) w501625
  rw [w060607.w400815] at w822701
  have w372155 : ∀ i, w594299 m x₀ i ∈ Q := fun i => w576452 (w822701 (i, ()))
  obtain ⟨l, w702372⟩ := nz x₀
  obtain ⟨c, hc⟩ : ∃ c : w340002, (c : ℂ) * T.ev x₀ (u l) = 1 := ⟨⟨_, inv_mem (by
    rw [hU]; exact (aeval_algebraMap_apply ℂ (fun i => (⟨_, w372155 i⟩ : Q)) (U l)).symm ▸ Subtype.property _)⟩, inv_mul_cancel₀ w702372⟩
  have c0 := left_ne_zero_of_mul_eq_one hc
  have w573381 : ∀ x i, E Subtype.val (fun a : finsuppAntidiag univ j => c * (map (algebraMap w340002 ℂ) (U i)).coeff a) (w594299 m x) = c * T.ev x (u i) := fun x i => by
    rw [hom (P := map (algebraMap w340002 ℂ) (U i)) (w := w594299 m x) (c := T.ev x (u i)) (j := j) fun s s0 => by
      rw [eval_map, ← aeval_def, show (fun i => s * w594299 m x i) = w594299 m (Units.mk0 s s0 • x) from
        funext fun i => ((m.w617143 i _ x).trans (congrArg (· * _) (pow_one s))).symm, ← hU]
      exact (hu i).2.1 _ x, mul_sum]
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  have un : w265173 (· ∈ Set.range (w594299 m)) P Subtype.val (w594299 m x₀) l
      fun i (a : finsuppAntidiag univ j) => c * (map (algebraMap w340002 ℂ) (U i)).coeff a := by
    refine ⟨?_, (w573381 _ _).trans hc⟩
    rintro _ ⟨x, rfl⟩
    simp only [w573381]
    refine ⟨(nz x).imp fun _ => mul_ne_zero c0, fun i s e => or_iff_not_imp_left.2 fun z => ?_⟩
    obtain ⟨P₀, hP⟩ := lift (p1 i l)
    obtain ⟨N, H, h⟩ := spec m.z (u i) (u l) P₀
    have z' := right_ne_zero_of_mul z
    have := h _ z'
    rw [(map_eq_zero_iff _ w570637).1 ((h _ ((map_ne_zero_iff _ w570637).2 fun e => z' (by rw [e, map_zero]))).trans
      (mul_eq_zero_of_right _ ((hP _ _).symm.trans (p2 i l)))), map_zero] at this
    rw [hP, eq_div_of_mul_eq z e, mul_div_mul_left _ _ c0]
    exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ z')
  refine ⟨c, fun e => c0 (congrArg Subtype.val e), fun i => ?_⟩
  have r := ((w127315 (m.κ → ℂ) ℂ _ (w427540 40) (c1 40) (K.P.v224196 (w427540 40) (k := 1)) _ (v720774 w296653 b n d p1 n' ((box j).2.trans ((w060607.v049081 (by omega) (by omega)).trans
    (w060607.w461592 (k := 1) b))) (fun a i => ((box j).1 a i).trans w915629) w822701 l i) () _ _ ⟨_, un, (w573381 ξ i).symm⟩).2
      (v892529 p1 w189535 ⟨x₀, rfl⟩ w372155 (y2 · l) ⟨ξ, rfl⟩ i)).1
  rw [w060607.w400815] at r
  have f : ∀ x, x ≤ F x := fun x => (w060607.w214441 9 x).trans (g.le x)
  have l1 := (w060607.w214441 (2 + 40) R).trans (f _)
  obtain ⟨S, s1, s2⟩ := ((en T m _ (up l1) (c • u i)).2 ((en T m _ (up (w060607.w214441 _ R)) _).1 ξ w570637 (by rw [map_smul]; exact r))).2.2.1 j (w915629.trans l1)
    (fun s x => by
      show T.ev _ _ = _ * T.ev _ _
      rw [map_smul, map_smul, mul_smul_comm]; exact congrArg _ ((hu i).2.1 s x)) fun γ a => by rw [map_smul, (hu i).1 γ a]
  refine ⟨S, w060607.w172116 s1 (((g.mono.iterate 2 (w349825 g (n := 5) (by omega) R)).trans_eq (Function.iterate_add_apply F 2 5 R).symm).trans
    (Function.monotone_iterate_of_id_le f (by omega : 2 + 5 ≤ 99) R)), s2⟩
end w399838.M.w658096
