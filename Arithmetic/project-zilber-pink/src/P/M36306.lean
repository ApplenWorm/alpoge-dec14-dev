import P.M50720
import P.M77511

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w399838.w293061
open MvPolynomial w810138.w250134.w036596 w581521.H w581521.H.w933133
open w299695 hiding w172116
open w810138.w250134 hiding w497977 w482091 w311250 w013606
attribute [local irreducible] w299695.E

theorem w297737 : ∀ (m k : ℕ) (S : Fin m → ℂ) (P : ℕ), w299695.w524132 P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L)
    (T : Fin r → L) (ξ : Fin m → L) (ev : w377109 T →+* ℂ) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ E ((k + m + 2) * m) P ∧
      v827334 S X (E k X) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := w248670 w172155.v527400 v783589.w381272 w632775.v750528 v783589.v480583
  intro m
  induction m with
  | zero =>
    intro k S P hP
    obtain ⟨L, _, _, _, T, ev, M⟩ := w630204 w632775.v750528 S (Z := E k P) (show 2 ≤ P by have := w069654 hP; omega) fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, w633640 _ _, M⟩
  | succ m ih =>
    intro k S P hP
    by_cases h : Indep S (E k P)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := w630204 w632775.v750528 S (show 2 ≤ P by have := w069654 hP; omega) h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, w633640 _ _, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, w085608⟩ := h
    obtain ⟨S', st⟩ := st m ℂ S f _ w085608 hf e0
    obtain ⟨r, X, L, _, _, _, T, w005195, ev, N, w517237, w390683, w763171, M⟩ := ih (k + 1) S' (E 1 (E k P)) ((hP.E k).E 1)
    have hX := ((hP.E k).E 1).mono w390683
    obtain ⟨w198598, ξ, N', M'⟩ := st _ L T w005195 ev N X _ (by have := w069654 hX; omega) (le_trans (v357555 (hP.E k)) w390683) M
    have w417174 : e ≤ X := b₀.trans (le_trans (by norm_num) hX)
    have l : X ^ e ≤ E 1 X := v357555 hX
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, ((w633640 k P).trans (w633640 1 _)).trans (w390683.trans w198598),
      l.trans ((w689939 1 w763171).trans ?_), {M' with indep := w858339 M'.indep ((w689939 k l).trans_eq (w579519 _ _ _))}⟩
    simp only [w579519]
    exact w848451 (by nlinarith) P

variable {σ L : Type} [Field L] {T : σ → L} {X Y : ℕ} {z : L}
theorem w758391 (h : w123946 X z) (l : X ≤ Y) : w123946 Y z :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).trans (Nat.cast_le.2 l), h.2.2.2⟩
theorem w893525 (T : σ → L) (hX : w299695.w524132 X) (h : w123946 X z) : ∃ c : ℤ, c ≠ 0 ∧ c.natAbs ≤ X ∧ w943200 T (c * z) (E 1 X) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  replace h : ∀ k, (P.coeff k).natAbs ≤ X := fun k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k))
  have := lead (T := T) (a := z) hX (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => by
    rw [Polynomial.coeff_map]; exact w177536 (h k)) (by
    rw [Polynomial.eval₂_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  rw [Polynomial.leadingCoeff_map_of_injective (C_injective _ _), eq_intCast, map_intCast] at this
  exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 P0, h _, this⟩
theorem w229669 {μ : σ →₀ ℕ} (h : μ.sum (fun _ e => e) ≤ Y) : w036596.v071449 (monomial μ (1 : ℤ)) Y := fun t ρ u v => by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (v i) _)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact (pow_le_pow_right₀ u h).trans (le_mul_of_one_le_left (by positivity) (w755410 _))
variable [CharZero L] [IsAlgClosed L]
theorem w870068 (j : L →+* ℂ) {z : ℂ} (h : w123946 X z) : ∃ y, j y = z ∧ w123946 X y ∧ IsAlgebraic ℚ y := by
  obtain ⟨P, P0, d, h, e⟩ := h
  obtain ⟨y, rfl⟩ := (IsAlgClosed.splits (P.map (Int.castRingHom L))).mem_range_of_isRoot
    ((Polynomial.map_ne_zero_iff Int.cast_injective).2 P0) (show ((P.map (Int.castRingHom L)).map j).IsRoot z by
      rw [Polynomial.map_map, Polynomial.IsRoot, Polynomial.eval_map, ← e, Polynomial.aeval_def]; congr 1; exact RingHom.ext_int _ _)
  have : Polynomial.aeval y P = 0 := j.injective (by rw [map_zero, ← e]; exact (Polynomial.aeval_algHom_apply j.toIntAlgHom y P).symm)
  exact ⟨y, rfl, ⟨P, P0, d, h, this⟩, IsAlgebraic.extendScalars (R := ℤ) Int.cast_injective ⟨P, P0, this⟩⟩
theorem w576080 {n : ℕ} {T : Fin n → L} (hT : IsTranscendenceBasis ℚ T) (pt : w377109 T →+* ℂ) :
    ∃ j : L →+* ℂ, ∀ a, IsAlgebraic ℚ a → j a = val pt a := by
  obtain ⟨t, ht⟩ := (w810138.F.w094303 ⊥ (Cardinal.mk_le_aleph0_iff.1 (Subfield.closure_empty (K := ℂ) ▸
    (Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl)))).2 n
  obtain ⟨j, -⟩ := v602423 hT (ht.restrictScalars (R := ℚ) (algebraMap ℚ _).injective)
  have := U.w361913 hT
  let B := (algebraicClosure ℚ L).toSubfield
  have hB : ∀ a : B, B.subtype a ∈ w377109 T := fun a => w160371.2 fun O _ q =>
    (w912447 (algebraMap ℚ L)).1 (mem_algebraicClosure_iff.1 a.2).isIntegral O q
  let e := RingEquiv.ofBijective _ (j.comp B.subtype).rangeRestrictField_bijective
  obtain ⟨s, hs⟩ := (w810138.F.w094303 (j.comp B.subtype).fieldRange (Set.countable_range (j.comp B.subtype)).to_subtype).1
    ((pt.comp (B.subtype.codRestrict _ hB)).comp e.symm.toRingHom)
  exact ⟨s.toRingHom.comp j, fun a h => (hs (e ⟨a, mem_algebraicClosure_iff.2 h⟩)).trans
    ((congrArg (pt.comp (B.subtype.codRestrict _ hB)) (e.symm_apply_apply _)).trans
      (w273828 pt (hB ⟨a, mem_algebraicClosure_iff.2 h⟩)).symm)⟩

section
variable {n Z : ℕ} {T : Fin n → L} {ev : w377109 T →+* ℂ}
theorem w658563 (w512847 : w299695.w524132 Z) (ind : Indep (fun j => val ev (T j)) (E 1 Z)) (a : L) (h : w943200 T a Z) (z : val ev a = 0) : a = 0 :=
  by_contra fun a0 => by
    obtain ⟨F, w042989, w459039, w367924⟩ := v375454 (T := T) w512847 {a} (le_trans (by simp) (w069654 w512847)) (by simpa using h)
    exact w042989 (ind F w459039 (by rw [← w921950 ev (w113124 T), ← div_mul_cancel₀ (aeval T F) a0]; exact
      (v939105 ev (w727165 (w367924   a (Finset.mem_singleton_self a)).v703851) (w727165 h.v703851)).trans (by rw [z, mul_zero])))
theorem v233583 (w512847 : w299695.w524132 Z) (gp : ∀ a, w943200 T a (E 1 Z) → val ev a = 0 → a = 0) {τ : Type} [Fintype τ] {w : τ → L} {ν : ℕ}
    {f : MvPolynomial τ ℤ} (a : Fintype.card τ ≤ Z) (b : 0 < ν) (c : ν ≤ Z) (d : ∀ i, w943200 T (ν * w i) Z) (g : w036596.v071449 f Z)
    (z : aeval (fun i => val ev (w i)) f = 0) : aeval w f = 0 := by
  have q : ∀ i, w i ∈ w377109 T := fun i => w090558 b (w727165 (d i).v703851)
  exact (mul_eq_zero.1 (gp _ (w066701 _ τ L T w _ _ ν w512847 a b c d (w919289 w512847 g)) (by
    rw [v939105 ev (pow_mem (natCast_mem _ _) _) (w713358 _ q f), w921950 ev q, z, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 b.ne'))
theorem v281426 {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} (h : P.totalDegree ≤ X) : P.support.card ≤ (X + 1) ^ Fintype.card κ := by
  classical
  exact (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.range (X + 1)) (fun μ : κ →₀ ℕ => (μ : κ → ℕ))
    (fun μ m => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ((monomial_le_degreeOf i m).trans
      ((degreeOf_le_totalDegree P i).trans h)))) fun _ _ _ _ e => DFunLike.coe_injective e).trans_eq (by simp)
theorem w613676 (hX : w299695.w524132 X) {N : ℕ} (w314287 : 0 < N) (w450665 : N * X.factorial ≤ E 1 X) (h : w123946 X z) :
    w943200 T ((N * X.factorial : ℕ) * z) (E 1 (E 1 (E 1 X))) := by
  obtain ⟨c, c0, c1, c2⟩ := w893525 T hX h
  obtain ⟨d, hd⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial (Int.natAbs_pos.2 c0) c1).mul_left N))
  have := c2.v957874 (hX.E 1) c2 d 0 (le_trans (Nat.le_of_dvd (mul_pos w314287 X.factorial_pos)
    (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 (Dvd.intro_left c hd.symm)))) w450665) (Nat.zero_le _)
  rwa [Int.cast_zero, zero_mul, sub_zero, ← mul_assoc, ← Int.cast_mul, mul_comm d, ← hd, Int.cast_natCast] at this
theorem w779695 (hX : w299695.w524132 X) {κ : Type} [Fintype κ] (w766565 : Fintype.card κ ≤ X) {ξ : κ → L} {N : ℕ} (w314287 : 0 < N) (w966260 : N ≤ X)
    (int : ∀ i, w943200 T (N * ξ i) X) (gp : ∀ a, w943200 T a (E 1 (E 1 (E 1 (E 1 X)))) → val ev a = 0 → a = 0) {j : L →+* ℂ}
    (hj : ∀ a, IsAlgebraic ℚ a → j a = val ev a) {P : MvPolynomial κ ℂ} (hP : v071449 X P) (z : eval (fun i => val ev (ξ i)) P = 0) :
    eval (fun i => j (ξ i)) P = 0 := by
  have w450665 : N * X.factorial ≤ E 1 X := v357555 hX
  have f1 : X.factorial ≤ E 1 X := v357555 hX
  have c1 : Fintype.card κ + (X + 1) ^ Fintype.card κ ≤ E 1 X := v357555 hX
  have l1 := w633640 1 X
  have c2 : E 1 X + (1 + X) ≤ E 1 (E 1 X) := v357555 (hX.E 1)
  have w166225 := w633640 1 (E 1 (E 1 X))
  have cs := v281426 hP.1
  choose y w223984 y2 w501625 using fun μ => w870068 j (hP.2 μ)
  obtain ⟨f, f2, v⟩ : ∃ f : MvPolynomial (κ ⊕ P.support) ℤ, w036596.v071449 f (E 1 X + (1 + X)) ∧ ∀ φ : L → ℂ, (∀ μ, φ (y μ) = P.coeff μ) →
      aeval (fun i => φ (Sum.elim ξ (fun μ : P.support => y μ.1) i)) f = eval (fun i => φ (ξ i)) P :=
    ⟨∑ μ : P.support, MvPolynomial.X (.inr μ) * rename .inl (monomial μ.1 (1 : ℤ)), w530893 (fun μ _ =>
      w234773 (w913296 _) (w807417 _ (w229669 ((le_totalDegree μ.2).trans hP.1)))) (by
        rw [Finset.card_univ, Fintype.card_coe]; exact le_trans (by omega) Nat.lt_two_pow_self.le), fun φ h => by
      rw [eval_eq, map_sum, ← Finset.sum_coe_sort P.support]
      exact Finset.sum_congr rfl fun μ _ => by simp [aeval_rename, aeval_monomial, h, Finsupp.prod]⟩
  have := v233583 (((hX.E 1).E 1).E 1) gp (w := Sum.elim ξ fun μ : P.support => y μ.1) (f := f)
    (by rw [Fintype.card_sum, Fintype.card_coe]; omega) (mul_pos w314287 X.factorial_pos) (by omega) (Sum.forall.2 ⟨fun i => by
      rw [Nat.cast_mul, mul_right_comm]
      exact (((int i).up 1).mul (hX.E 1) (w994616 (hX.E 1) f1)).up 1, fun μ => w613676 hX w314287 w450665 (y2 μ)⟩) (w172116 f2 (c2.trans w166225))
    ((v _ fun μ => (hj _ (w501625 μ)).symm.trans (w223984 μ)).trans z)
  rw [← v j w223984, ← w068517.w214489, this, map_zero]
end

theorem w511838 {c : ℤ} (h : |c| ≤ 1) (l : 1 ≤ Y) : w123946 Y (c : ℂ) := w758391 ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c,
  (Polynomial.natDegree_X_sub_C c).le, fun i => by
    rcases i with _ | _ | i <;> simp [Polynomial.coeff_X, Polynomial.coeff_C, h, -eq_intCast], by simp⟩ l
theorem w233003 {τ : Type} {e : σ → τ} (inj : Function.Injective e) {P : MvPolynomial σ ℂ} (h : v071449 Y P) (l : 1 ≤ Y) : v071449 Y (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun m => by
    by_cases q : ∃ u, Finsupp.mapDomain e u = m
    · obtain ⟨u, rfl⟩ := q
      rw [coeff_rename_mapDomain e inj]; exact h.2 u
    · rw [coeff_rename_eq_zero _ _ _ fun u hu => (q ⟨u, hu⟩).elim]
      simpa using w511838 (c := 0) (by simp) l⟩
variable {D : w581521.w063846} {𝒞 : D.v410370} {ζ : ℂ} {R Z : ℕ}
theorem w651823.mono {m c c' : ℕ} (h : w651823 𝒞 ζ m c) (l : c ≤ c') : w651823 𝒞 ζ m c' := fun p Y Λ y x a c₀ b => (h p Y Λ y x a c₀ b).imp
  fun _ h => ⟨h.1, h.2.1.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) l)), h.2.2⟩
theorem w603415 (h : w290879 𝒞 ζ R) (l : R ≤ Y) {κ : Type} {s : κ → ℂ} {G : w141995 κ} {pt} (g : w551207 s G pt Y Z) {e : Option (Fin (𝒞.r 3)) → κ}
    (inj : Function.Injective e) {x c₀} (hx : x ∈ D.X) (x0 : 𝒞.θ 3 x c₀ ≠ 0) (hs : ∀ o, s (e o) = o.elim ζ (w810138.F.v343061 (𝒞.θ 3) c₀ x)) :
    ∃ p ∈ D.X, 𝒞.θ 3 p c₀ ≠ 0 ∧ ∀ o, G.j (G.ξ (e o)) = o.elim ζ (w810138.F.v343061 (𝒞.θ 3) c₀ p) := by
  classical
  obtain ⟨-, r, z, h⟩ := h
  obtain ⟨𝓟, p1, p2⟩ := h c₀
  have w590009 : 1 ≤ Y := by omega
  obtain ⟨U, u, t0⟩ := (𝒞.base 3 three_pos dvd_rfl).1.model.w344779 x hx
  have t : ∀ c ∈ U, w810138.F.v343061 (𝒞.θ 3) c₀ x c ≠ 0 := fun c m => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 c m) x0
  obtain ⟨p, a, b, d⟩ := (p2 (fun c => G.j (G.ξ (e (some c)))) ⟨U, u, Finset.prod_ne_zero_iff.2 fun c m q => t c m
    ((hs (some c)).symm.trans (by rw [← g.ev, (map_eq_zero G.j).1 q, v767216]))⟩).1 fun P m => (eval_rename (e ∘ some) (fun i => G.j (G.ξ i)) P).symm.trans
      (g.alg _ (w233003 (inj.comp (Option.some_injective _)) ⟨(p1 P m).1.trans l, fun μ => w758391 ((p1 P m).2 μ) l⟩ w590009) (by
        rw [eval_rename, show s ∘ e ∘ some = _ from _root_.funext fun c => hs (some c)]
        exact (p2 _ ⟨U, u, Finset.prod_ne_zero_iff.2 t⟩).2 ⟨x, hx, x0, rfl⟩ P m))
  refine ⟨p, a, b, Option.forall.2 ⟨?_, fun c => (congrFun d c).symm⟩⟩
  have := g.alg (C ζ - MvPolynomial.X (e none)) ⟨(totalDegree_sub _ _).trans (by simpa using w590009), fun m => by
    rw [coeff_sub, coeff_C, MvPolynomial.X, coeff_monomial]
    split_ifs with a b
    · exact absurd (b.trans a.symm) (by simp)
    · simpa using w758391 z l
    · simpa using w511838 (c := -1) (by simp) w590009
    · simpa using w511838 (c := 0) (by simp) w590009⟩ (by simp [hs])
  rw [map_sub, eval_C, eval_X, sub_eq_zero] at this
  exact this.symm

end w399838.w293061
