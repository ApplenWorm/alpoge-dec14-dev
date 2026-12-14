import P.M73138
import P.M77392
import P.M99357
import P.M95820

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.Z.w404568
open w581521 w581521.Z w581521.H w399838.K
open w810138 (w478944)
open w810138.F (v343061)
section
variable {b r r' r'' : ℕ} (B : w524132 b) (h : r ≤ b) (h' : r' ≤ b) {G : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (g : w671894 b G)
include B h h' g
theorem v560712 (c : Fin r') : w671894 (A 1 b) fun u : Fin r' → ℂ => ∃ v, G (v, u) ∧ u c = 1 := by
  have : w219439 (w407511 B) r 0 := ⟨h⟩
  have : w219439 (w407511 B) r' 0 := ⟨h'⟩
  have := (w673381.v376620 (s := w407511 B) g).comp
  exact w078961 B
theorem v720774 (h'' : r'' ≤ b) {G' : (Fin r → ℂ) × (Fin r'' → ℂ) → Prop} (g' : w671894 b G') (i j : Fin r'') :
    w671894 (A 1 b) fun p : (Fin r' → ℂ) × ℂ => ∃ v w, G (v, p.1) ∧ G' (v, w) ∧ (w j = 0 → p.2 = 0) ∧ (¬ w j = 0 → p.2 * w j = w i) := by
  have : w219439 (w407511 B) r 0 := ⟨h⟩
  have : w219439 (w407511 B) r' 0 := ⟨h'⟩
  have : w219439 (w407511 B) r'' 0 := ⟨h''⟩
  have := (w673381.v376620 (s := w407511 B) g).comp
  have := (w673381.v376620 (s := w407511 B) g').comp
  exact w078961 B
theorem v922245 {G' : (Fin r → ℂ) × (Fin r → ℂ) → Prop} (g' : w671894 b G') (c₀ : Fin r) (c : Fin r') (T : Finset (Fin r')) :
    w108942 w884241 (A 1 b) fun O (_ : Unit) => ¬ ∃ u v w, G (v, u) ∧ G' (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧ u c = 1 ∧ (∀ i, u i ∈ O.1) ∧
      ¬ O.1.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O.1 ∧ O.1.valuation (w i - v i) < 1 := by
  have : w219439 (w407511 B) r 0 := ⟨h⟩
  have : w219439 (w407511 B) r' 0 := ⟨h'⟩
  have := (w673381.v376620 (s := w407511 B) g).w321856.comp
  have := (w673381.v376620 (s := w407511 B) g').w321856.comp
  exact w078961 B
end
variable {κ : Type} {x y z : κ → ℂ} {D : w063846} {C : D.v410370} {b M a : ℕ} {𝒜 : Fin (a + 1) → w427199 D.n ℚ}
theorem v749107 : w478944 x z → w478944 y z → w478944 x y := fun ⟨s, p, e⟩ ⟨t, q, e'⟩ =>
  ⟨t⁻¹ * s, mul_ne_zero (inv_ne_zero q) p, by rw [mul_smul, ← e, e', inv_smul_smul₀ q]⟩
theorem v780494 (x : κ → ℂ) : w478944 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem v592540 (h : w478944 x y) (i j : κ) : y i / y j = x i / x j := by
  obtain ⟨s, p, rfl⟩ := h; exact mul_div_mul_left _ _ p
theorem w153357 {c : κ} (n : x c ≠ 0) : w478944 x fun i => x i / x c := ⟨_, inv_ne_zero n, funext fun _ => div_eq_inv_mul _ _⟩
theorem v527400 (h : w478944 x y) {c : κ} (e : y c = 1) : x c ≠ 0 ∧ (fun i => x i / x c) = y :=
  ⟨let ⟨_, _, q⟩ := h; right_ne_zero_of_mul_eq_one ((congrFun q c).symm.trans e), funext fun i => by rw [← v592540 h, e, div_one]⟩
theorem w456755 (y : w295602 D.n ℝ) : v481252 D 1 y = y := by simp [v481252]
theorem w971867 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v481252 D (w430843 γ) y = v089970 γ y := congrFun (v286093.w555126 γ) y
variable (l : w016176 C b M 𝒜)
include l
theorem w166225 : 3 ∣ M := l.lv.1.2.1.elim fun _ h => (dvd_mul_right _ _).trans h.1
theorem w586492 : w671894 b (w249888 C M 3 1) := l.lv.2 ▸ l.w309973.1 0
theorem up {v u} (h : w249888 C M 3 1 (v, u)) {p} (m : p ∈ D.X) (e : w478944 (C.θ M p) v) : w478944 (C.θ 3 p) u := by
  obtain ⟨q, n, s, t⟩ := h
  rw [w456755] at t
  exact v749107 (((C.base 3 three_pos dvd_rfl).1.sep _ m _ n).2 ((((C.base M l.lv.1.1 (w166225 l)).1.sep _ m _ n).1 (v749107 e s)).imp fun _ =>
    And.imp_left fun k => w234091.w912113 (w166225 l) k)) (v749107 (v780494 _) t)
theorem w022064 (B : w524132 b) {M' α} (s : C.r M' ≤ b) (g : w671894 b (w249888 C M M' α)) {p} (m : p ∈ D.X) {c} (n : C.θ 3 p c ≠ 0) (i j) :
    w816339 ℂ (A 7 b) (v343061 (C.θ 3) c p) (v343061 (C.θ M') j (v481252 D α p) i) := by
  have := l.sz.1
  have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  have : Countable (w473129 D.n) := Units.val_injective.countable
  refine w318323 ((v783589.w180934 (Fin (C.r 3) → ℂ) ℂ _ (w367014 B (w214441 1 b)) (le_trans (by simp [v811181, v405338.ι]; omega) (w214441 1 b)) (P.v224196 (w367014 B (w214441 1 b)) (k := 1))
    _ (v720774 B (by omega) (by omega) (w586492 l) s g i j) () _ _ ⟨_, _, ⟨p, m, v780494 _, (w456755 p).symm ▸ w153357 n⟩, ⟨p, m, v780494 _, v780494 _⟩, fun z => by simp [v343061, z],
      div_mul_cancel₀ _⟩).2 ((Set.countable_range fun γ => v343061 (C.θ M') j (v481252 D α (v089970 γ p)) i).mono ?_)).1 ((w541192 2 1 b).trans_le (w599283 (by omega) b))
  rintro t ⟨v, w, k, ⟨q, o, e, e'⟩, z, z'⟩
  obtain ⟨γ, -, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep _ m _ o).1 (v749107 (w153357 n) (up l k o e))
  refine ⟨γ, (v592540 e' i j).symm.trans ?_⟩
  by_cases y : w j = 0
  · exact (div_eq_zero_iff.2 (.inr y)).trans (z y).symm
  · exact (div_eq_iff y).2 (z' y).symm
omit l
theorem w186730 : w788443 := fun D C b M a 𝒜 B l c => by
  have := l.sz.1
  refine ⟨w474077 ?_ (w599283 (j := 1) (by omega) b), fun p m n c₀ => Sum.forall.2 ⟨fun i => ?_, fun j => w022064 l B (by omega) (l.w309973.1 j.1) m n _ _⟩⟩
  · convert v560712 B (by omega) (by omega) (w586492 l) c using 3 with u
    exact ⟨fun ⟨p, m, n, e⟩ => e ▸ ⟨_, ⟨p, m, v780494 _, (w456755 p).symm ▸ w153357 n⟩, div_self n⟩, fun ⟨_, ⟨p, m, _, t⟩, e⟩ => ⟨p, m, v527400 (w456755 p ▸ t) e⟩⟩
  · have := w022064 l B (by omega) (l.w309973.2 1 (one_mem _)) m n i c₀
    rwa [w971867, v286093.v834731] at this
theorem w031609 (N n : ℕ) (p0 : 0 < N) : ∃ p : ℕ, p.Prime ∧ n < p ∧ ∃ O : ValuationSubring ℂ, O.valuation p < 1 ∧ O.valuation N = 1 := by
  obtain ⟨p, k, q⟩ := Nat.exists_infinite_primes (N + n + 1)
  obtain ⟨O, w802905, w538570⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring fun e => by
    obtain ⟨⟨_, t, rfl⟩, e⟩ := (Ideal.span_singleton_eq_top.1 e).exists_right_inv
    exact (Nat.prime_iff_prime_int.1 q).not_unit (.of_mul_eq_one t (Int.cast_injective (α := ℂ) (by simpa using congrArg Subtype.val e)))
  have v : O.valuation p < 1 := O.mem_nonunits_iff.1 (w538570 ⟨p, Ideal.mem_span_singleton_self _, map_natCast _ p⟩)
  refine ⟨p, q, by omega, O, v, ((O.valuation_le_one_iff _).2 (natCast_mem O N)).eq_of_not_lt fun t => ?_⟩
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 (Nat.coprime_of_lt_prime p0.ne' (by omega) q)
  have i := fun (u : ℤ) (x : ℂ) (h : O.valuation x < 1) => (map_mul O.valuation (u : ℂ) x).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 (intCast_mem O u)) zero_le h)
  exact (O.valuation.map_add_lt (i u _ v) (i w _ t)).ne (by rw [show (u * p + w * N : ℂ) = 1 by exact_mod_cast e, map_one])
theorem w497288 (fr : w098449) : w670279 := fun D C b M a 𝒜 B l p q k O o x m γ t c₀ nb n n' z => by_contra fun f => by
  have := l.sz.1
  obtain ⟨N, p0, fr⟩ := fr D C M l.lv.1.1 (w166225 l)
  obtain ⟨j, w271445⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne x m)
  obtain ⟨c, -, w382937⟩ := Finset.univ.exists_max_image (fun i => O.valuation (C.θ 3 x i)) ⟨j, Finset.mem_univ j⟩
  have c0 : C.θ 3 x c ≠ 0 := fun e => w271445 (by simpa [e] using w382937 j (Finset.mem_univ j))
  have c1 : ∀ i, C.θ 3 x i / C.θ 3 x c ∈ O := fun i => by
    rw [← O.valuation_le_one_iff, map_div₀]; exact div_le_one_of_le₀ (w382937 i (Finset.mem_univ i)) zero_le
  refine nb ⟨c, c1, c0, fun T s => by_contra fun u => v783589.v863990 _ (fun O _ => ¬ ∃ u v w, w249888 C M 3 1 (v, u) ∧ w249888 C M M (w430843 γ) (v, w) ∧ v c₀ = 1 ∧ w c₀ = 1 ∧
    u c = 1 ∧ (∀ i, u i ∈ O) ∧ ¬ O.valuation (∏ i ∈ T, u i) < 1 ∧ ∀ i, v i ∈ O ∧ O.valuation (w i - v i) < 1) (w367014 B (w214441 1 b)) (v922245 B (by omega) (by omega) (w586492 l) (l.w309973.2 γ t) c₀ c T)
    (fun n => ?_) p q ((w599283 (by omega) b).trans_lt k) O o ⟨_, _, _, ⟨x, m, w153357 n, (w456755 x).symm ▸ w153357 c0⟩, ⟨x, m, w153357 n, (w971867 γ x).symm ▸ w153357 n'⟩,
      div_self n, div_self n', div_self c0, c1, u, z⟩⟩
  obtain ⟨p, q, k, O, o, o'⟩ := w031609 N n p0
  refine ⟨p, q, k, O, o, fun ⟨u, v, w, g', ⟨x, m, e, e'⟩, v1, w247127, u1, w780697, w991243, z⟩ => ?_⟩
  rw [w971867] at e'
  have g := up l g' m e
  obtain ⟨n, rfl⟩ := v527400 e v1
  obtain ⟨n', rfl⟩ := v527400 e' w247127
  refine f (fr x m γ t O c₀ o' (fun ⟨d, d1, d2, d3⟩ => w991243 (lt_of_le_of_lt ?_ (d3 T s))) n n' z)
  simp only [map_prod, ← v592540 g, map_div₀]
  have d0 : u d ≠ 0 := let ⟨_, s, e⟩ := g; (congrFun e d).trans_ne (mul_ne_zero s d2)
  exact Finset.prod_le_prod' fun i _ => (le_div_iff₀ (O.valuation.pos_iff.2 d0)).2 (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (w780697 d)))
end w399838.Z.w404568
