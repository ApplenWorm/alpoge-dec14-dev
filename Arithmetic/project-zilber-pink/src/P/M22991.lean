import P.M78878
import P.M20114
import P.M42837
import P.M13995
import P.M01072
import P.M15253
import P.M06210

set_option autoImplicit false
noncomputable section
namespace w399838.Q.H
open w581521 MvPolynomial w399838.K w399838.w558391 w399838.B.w529675 w399838.B.w625294 Set w693945
variable {D : w063846} {r N k j : ℕ} {θ : Fin r → w196953 D.L D.y₀ → ℂ} {Γ : Subgroup (w473129 D.n)} {η : ℂ}

theorem w211252 (h : ∀ i, w232148 D.L D.y₀ Γ k (θ i)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous j) :
    w232148 D.L D.y₀ Γ (k * j) fun B => eval (θ · B) P := by
  rw [show (fun B => eval (θ · B) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) * ∏ i, θ i ^ m i from funext fun B => by simp [eval_eq']]
  refine Finset.sum_induction _ _ (fun _ _ => w686981) w559472 fun m a => ?_
  have := w186820 (k := 0) (f := fun _ => P.coeff m) ⟨analyticOn_const, fun _ _ _ _ _ => by simp, fun _ _ _ _ _ => rfl, ‖P.coeff m‖ ^ 2,
    fun _ _ _ => by simp⟩ (w426605 Finset.univ fun i => w468676 (h i) (m i))
  rwa [zero_add, ← Finset.mul_sum, ← Finsupp.degree_eq_sum, show m.degree = j from
    by_contra fun n => mem_support_iff.1 a (p.coeff_eq_zero n)] at this
theorem w084999 {σ : Type} {P : MvPolynomial σ ℤ} (h : w117227 k P) (l : k ≤ N) : w117227 N P := ⟨h.1.trans l, fun m => (h.2 m).trans (Nat.cast_le.2 l)⟩
theorem w320304 : w265480 w927159 := ⟨fun _ _ h => J.v104270 20 (Nat.add_le_add_right h 9), fun R => (J.w424496 6 9 R).trans (ack_mono_left _ (by decide))⟩
theorem w601501 : w524132 (w927159 k) := le_trans (by decide) (J.w531275 (m := 19) (i := 3) (by decide) (by decide) _)
theorem w636913 (h : k ≤ N) : A j k ≤ A j N := (J.v104270 6).iterate j h
attribute [local irreducible] A w927159
theorem w180622 (b : w524132 N) {x x' : Fin r → ℂ} (e : Eqv w864701 N () x () x') {i : Fin r} (h : x i = 1) : x' i = 1 := by
  have := e (X (i, ())) (C 1) (w913296 (le_trans (by decide) b) _) (w060607.w907492 (w424436.w428646 b))
  rw [ev, ev, ev, ev, eval_X, eval_X, eval_C, eval_C] at this
  exact this.1 h
theorem w580284 (b : w524132 N) (c : r + 1 ≤ N) (a : w123946 N η) {P : MvPolynomial (Option (Fin r)) ℂ} (h : v071449 N P) :
    ∃ Q, v071449 (A 1 N) Q ∧ ∀ x, eval x Q = eval (fun o => o.elim η x) P := by
  have l : 1 ≤ N := le_trans (by decide) b
  have p1 : w704041 ℂ N fun (x : Fin r → ℂ) (o : Option (Fin r)) => o.elim η x := by
    rintro ⟨_ | i, _⟩
    · refine ⟨C η, w060607.w907492 a, fun _ => ?_⟩
      rw [ev, eval_C]; rfl
    · refine ⟨X (i, ()), w913296 l _, fun _ => ?_⟩
      rw [ev, eval_X]; rfl
  have p2 : w704041 ℂ N fun v : Option (Fin r) → ℂ => eval v P := fun _ => by
    refine ⟨rename (fun i => (i, ())) P, w807417 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h, fun v => ?_⟩
    exact (eval_rename (fun i => (i, ())) (fun p : Option (Fin r) × Unit => v p.1) P).symm
  obtain ⟨Q, w087246, w105579⟩ := (v783589.w455305 ℂ _ _ N b (((w405148 _).trans (Fintype.card_fin r)).trans_le (le_self_add.trans c))
    (((w405148 _).trans (by simp)).trans_le c)).2.2.2.2.1 ℂ _ _ p1 p2 ()
  exact ⟨rename (Prod.fst : Fin r × Unit → Fin r) Q, w807417 (v381367 l) (fun _ _ e => Prod.ext e rfl) w087246, fun x =>
    (eval_rename (Prod.fst : Fin r × Unit → Fin r) x Q).trans (w105579 x).symm⟩
theorem v600458 (b : w524132 N) (c : r ≤ N) (a : w123946 (A 2 N) η) {P : MvPolynomial (Option (Fin r)) ℤ} (h : w117227 N P) :
    ∃ Q, v071449 (A 3 N) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P :=
  (w580284 (w641148 b) (w693945.ad (j := 1) b (v381367 c) (w220534 b (by decide))) a (w456392 (w909238.w813371.w365974 b h) (v381367 le_rfl))).imp fun _ q =>
    ⟨w456392 q.1 w400815.le, fun x => (q.2 x).trans (eval_map _ _ _)⟩
theorem v407895 {n κ R : ℕ} (b : w524132 R) (c : n ≤ R) (l : κ ≤ R) : w131897 n κ (A 3 R) 1 * A 4 R ≤ A 9 R :=
  v665522 b ((U.w313887.w301140 _ _).trans ((ack_le_ack (by decide) (w693945.ad (j := 6) b (w693945.ad b (w693945.ad b (w743159 (by decide)) (w220534 b (by decide))) (v381367 l))
    (w693945.ad b (w693945.w857491 b (v381367 c) (w220534 b (by decide))) (w220534 b (by decide))))).trans_eq w160126.symm)) (w743159 (by decide))
variable (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (w357546 : v568754.w846000) (w131407 : B.w645653) (n1 : w810138.F.w966260)
include lv fr ho w357546 w131407 n1
theorem w082701 {M s : ℕ} {ζ : ℂ} (w942729 : D.n ≤ s) (M0 : 0 < M) (w097175 : v827334 D.L D.y₀ θ M (w927159 s) ζ)
    (w236842 : v475981 D.L D.y₀ θ M ζ (w131897 D.n (w927159 (w927159 s))) (w927159 (w927159 s))) (eq : v519074 D.L D.y₀ θ M fun ω => w927159 (ω + s)) :
    w545457 D.L D.y₀ θ M fun b => w927159^[12] (b + s) := fun Γ u v V c b z => by
  obtain ⟨d, d0, w287158, up', -⟩ := v568754.w558391.w622782 lv fr ho (Γ := D.w499190 M) (u.trans v)
  obtain ⟨k, -, -, f1, -⟩ := w097175.form
  choose φ p1 p2 using fun i => up' _ _ (f1 i)
  obtain ⟨φ, rfl⟩ : ∃ Θ : w295602 D.n ℝ → Fin r → ℂ, φ = fun i y => Θ y i := ⟨fun y i => φ i y, rfl⟩
  have w579066 := fun y F h => pow_ne_zero k (d0 y F h)
  have w207706 : ∀ y F, w012146 D.L D.y₀ y F → φ y = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  have cn : ∀ W ⊆ D.X, v439092 D.L D.y₀ θ W = w915899 φ W := fun W w => Set.ext fun x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, _, div_ne_zero s0 (w579066 y F h), by rw [w207706 y F h, smul_smul, div_mul_cancel₀ _ (w579066 y F h)]; exact e⟩,
      fun ⟨y, a, s, s0, e⟩ => (w287158 y (w a)).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero s0 (w579066 y F h), by rw [e, w207706 y F h, smul_smul]; rfl⟩⟩
  have c0 : ∀ y ∈ D.X, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ v439092 D.L D.y₀ θ {y}, p x) ↔ ∀ s : ℂ, s ≠ 0 → p (s • φ y) := fun y a p => by
    rw [cn _ (singleton_subset_iff.2 a)]
    exact ⟨fun h s s0 => h _ ⟨y, rfl, s, s0, rfl⟩, by rintro h _ ⟨_, rfl, s, s0, rfl⟩; exact h s s0⟩
  have c1 : ∀ 𝒢, {y ∈ v202846 D.L D.y₀ | ∀ P ∈ 𝒢, ∀ x ∈ v439092 D.L D.y₀ θ {y}, eval x P = 0} = w381933 D.X φ 𝒢 := fun 𝒢 =>
    Set.ext fun y => and_congr_right fun a => forall₂_congr fun P _ => c0 y a _
  have cl : ∀ 𝒢, v556251 D.L D.y₀ (D.w499190 M) (w381933 D.X φ 𝒢) := fun 𝒢 => by
    refine ⟨{f | ∃ P ∈ 𝒢, ∃ n ≤ P.totalDegree, f = fun B => eval (θ · B) (homogeneousComponent n P)}, ?_, Set.ext fun y =>
      and_congr_right fun a => ⟨fun h => ?_, fun h P p => (v532100 P _).2 fun n l => (w287158 y a).elim fun F w => ?_⟩⟩
    · rintro _ ⟨P, -, n, -, rfl⟩
      exact ⟨_, w211252 f1 (homogeneousComponent_isHomogeneous n P)⟩
    · rintro _ ⟨P, p, n, l, rfl⟩ F w
      have := (v532100 P _).1 (h P p) n l
      rw [w207706 y F w, w228282.w145791 (homogeneousComponent_isHomogeneous n P)] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (w579066 y F w))
    · rw [w207706 y F w, w228282.w145791 (homogeneousComponent_isHomogeneous n P)]
      exact mul_eq_zero_of_right _ (h _ ⟨P, p, n, l, rfl⟩ F w)
  have w684624 : ∀ W, v556251 D.L D.y₀ (D.w499190 M) W → ∃ 𝒢, W = w381933 D.X φ 𝒢 := fun W w =>
    let ⟨_, _, _, _, _, 𝒢, _, e⟩ := (w236842 _ le_rfl (u.trans v) W w).1; ⟨𝒢, e.trans (c1 𝒢)⟩
  have zc : ∀ N a W, w524132 N → r ≤ N → a ≤ N → w838303 D.L D.y₀ θ a W → ∃ 𝒢, (∀ P ∈ 𝒢, v071449 (A 3 N) P) ∧ W = w381933 D.X φ 𝒢 := by
    rintro N a _ B c l ⟨η, ⟨P, p⟩, 𝓔, x, rfl⟩
    choose Q w087246 w105579 using fun G : 𝓔 => v600458 B c (w909238.w813371.w313822 B p.1 (w084999 p.2.1 l) p.2.2) (w084999 (x _ G.2) l)
    exact ⟨range Q, forall_mem_range.2 w087246, Eq.trans (by simp only [forall_mem_range, w105579, Subtype.forall]) (c1 _)⟩
  have le := w001584
  have w456038 : w927159 s ≤ w927159 (b + s) := w320304.mono le_add_self
  have w475049 := w320304.mono w456038
  have B : w524132 (w927159 (w927159 (b + s))) := w601501
  have w303567 : b + s ≤ w927159 (w927159 (b + s)) := (le _).trans (le _)
  have w824431 := (le _).trans w475049
  have w353047 : ∀ j, j ≤ 63 → A j (w927159^[3] (w927159 (w927159 (b + s)))) ≤ w927159^[12] (b + s) := fun j l =>
    (w349825 w320304 (n := 7) l _).trans (Function.iterate_add_apply w927159 7 5 (b + s)).ge
  beta_reduce
  generalize w927159^[12] (b + s) = E, w927159 (w927159 (b + s)) = R at w475049 B w303567 w824431 w353047 ⊢
  have w355143 : ∀ j, j ≤ 18 → w927159 (A j R) ≤ w927159^[3] R := fun j l => (w320304.mono (w349825 w320304 (n := 2) l R)).trans (Function.iterate_succ_apply' w927159 2 R).ge
  have w491011 : R ≤ w927159^[3] R := (v381367 le_rfl).trans ((le _).trans (w355143 0 (by decide)))
  generalize w927159^[3] R = N at w353047 w355143 w491011
  have BN : w524132 N := B.trans w491011
  have rR := w097175.card.trans w824431
  obtain ⟨P₀, z0, w617143, w020316⟩ := w097175.alg
  obtain ⟨𝒱, v1, rfl⟩ := zc R b V B rR (by omega) z
  obtain ⟨K, g1, -, g2⟩ := U.w313887.w801345 v783589.w397363 (w641148 (j := 3) B)
  rw [w400815] at g1
  have az := w909238.w813371.w313822 B z0 (w084999 w617143 w824431) w020316
  obtain ⟨a1, a2, a3⟩ := (w236842 Γ u v _ c).2 (A 3 R) _ 1 K one_pos g1 (g2 _ (w203318 az (w743159 (by decide))))
    ⟨𝒱, fun P p => ⟨Nat.cast_le.2 (v1 P p).1, fun m => g2 _ ((v1 P p).2 m)⟩, (c1 _).symm⟩
  have o := v407895 B (w942729.trans (by omega)) w475049
  rw [Nat.cast_one, div_one, Real.rpow_one, ← Nat.cast_mul] at a2
  refine ⟨a1, (Nat.cast_le.1 a2).trans (o.trans ((le _).trans ((w355143 9 (by decide)).trans ((v381367 le_rfl).trans (w353047 0 (by decide)))))), fun W w => ?_⟩
  obtain ⟨-, S, s1, s2⟩ := a3 W w
  rw [← Nat.cast_mul, ← Nat.cast_pow] at s2
  obtain ⟨𝒮, w624511, rfl⟩ := zc N _ S BN (rR.trans w491011) ((w320304.mono (w693945.ad B (w693945.w857491 B o (v381367 w475049)) (v381367 (by omega)))).trans (w355143 11 (by decide)))
    ((eq Γ u v S).1 _ s2)
  have ar := w365333 lv M0 u v
  obtain ⟨T, -, q⟩ := w020806 lv w357546 w131407 (w885633 lv fr) (w399838.F.index lv M0) (Γ := Γ) (let ⟨_, T, t, h⟩ := w399838.F.index (D := D) lv M0
    ⟨ar.1, T, t, fun γ g => (h γ g).imp fun _ a => ⟨a.1, u a.2⟩⟩) u (w399838.F.w225675 lv)
  let := w845128 D.n
  have i : w381933 D.X φ 𝒱 ∩ w381933 D.X φ 𝒮 = w381933 D.X φ (𝒱 ∪ 𝒮) := Set.ext fun y =>
    ⟨fun h => ⟨h.1.1, fun P p => p.elim (h.1.2 P) (h.2.2 P)⟩, fun h => ⟨w092273 subset_union_left h, w092273 subset_union_right h⟩⟩
  have w636913 : A 3 R ≤ A 3 N := w636913 w491011
  have dX : w671894 (A 3 N) (· ∈ w915899 φ D.X) := by
    obtain ⟨𝓔, 𝓧, w209388, w574720⟩ := w097175.eqn
    have : ∀ {x x' : Fin r → ℂ}, Eqv w864701 (A 3 N) () x () x' → ∀ P ∈ 𝓔 ∪ 𝓧,
        aeval (fun o => o.elim ζ x) P = 0 ↔ aeval (fun o => o.elim ζ x') P = 0 := fun e P p =>
      let ⟨_, a, b⟩ := v600458 B rR az (w084999 (w209388 P p) w824431); b _ ▸ b _ ▸ w999366 (w220534 BN (by decide)) e (w456392 a w636913)
    rw [← cn _ le_rfl, show v439092 D.L D.y₀ θ D.X = _ from w574720]
    exact fun _ _ _ _ e h => ⟨fun P p => (this e P (.inl p)).1 (h.1 P p), h.2.imp fun P a => ⟨a.1, mt (this e P (.inr a.1)).2 a.2⟩⟩
  have w364621 := (eq Γ u v _).2 _ W w s1
  have w136914 := subset_inter ((w689640 inter_subset_left).trans (q.inv c)) ((w689640 inter_subset_right).trans (q.inv ((w131407 D Γ ar).2.2.1 _ s1.1.1).1))
  rw [i] at w364621 w136914
  have w371869 := w938321 cl w684624 q (w641148 BN) (v381367 (rR.trans w491011)) dX (fun P p => p.elim (fun p => w456392 (v1 P p) w636913) (w624511 P)) w136914 w364621
  rw [w400815] at w371869
  obtain ⟨𝒲, w638097⟩ := w684624 W (q.v337716 w.1.1)
  have w943191 : W ⊆ D.X := w638097.le.trans (sep_subset _ _)
  refine ⟨?_, fun d x hx i j => ?_⟩
  · have g := w083519 (w641148 BN) (v381367 (rR.trans w491011)) w371869 (mem_insert _ _)
    rw [w400815] at g
    have B' := w641148 (j := 25) BN
    obtain ⟨-, -, η, a1, -, -, a3, -⟩ := v783589.w397363 _ {z | w123946 (A 25 N) z} B' fun _ h => h
    have e : A 1 (A 25 N) ≤ A 1 (A 25 N) := le_rfl
    have e' : A 9 (A 25 N) ≤ E := w400815.le.trans (w353047 34 (by decide))
    choose H h1 h2 using fun q : {f ∈ w493594 φ W | v071449 (A 25 N) f} => w057762 v783589.w085240 a3 (R := E) ((w693945.up (w693945.ad B' e (v381367 le_rfl))).trans e')
      ((w693945.up (v665522 B' (w249014 B' e) (w693945.up e))).trans e') q.2.2
    refine ⟨η, w728843 (w203318 a1 ((w693945.up e).trans e')), range H, forall_mem_range.2 h1, Eq.trans (Eq.trans ?_ (c1 {f ∈ w493594 φ W | v071449 (A 25 N) f}).symm)
      (by simp only [forall_mem_range, h2, Subtype.forall])⟩
    exact ((w145587 w943191 le_rfl).trans (w092273 fun _ => And.left)).antisymm ((w838221 g).trans ((w300765 (w488557 w638097.le)).trans w638097.ge))
  · refine w728843 ?_
    rcases eq_or_ne (x j) 0 with o | o
    · rw [o, div_zero]; exact w060607.w031921 ((w220534 BN (by decide)).trans (w353047 0 (by decide)))
    obtain ⟨y, w223984, t, t0, rfl⟩ := (cn W w943191).le hx
    have w130284 : W.Countable := by
      obtain ⟨n, w415444⟩ := w131407 D Γ ar
      have e : w989219 D.L D.y₀ Γ = w810138.F.w989219 D.X (v568754.w296653 D Γ) := by
        unfold w989219; rw [show v556251 D.L D.y₀ Γ = _ from funext fun W => propext (w357546 D Γ v W)]; rfl
      have e' : dim D.L D.y₀ Γ = w810138.F.dim D.X (v568754.w296653 D Γ) := by unfold dim v043199; rw [e]; rfl
      have : Countable (w427199 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
      have : Countable (w473129 D.n) := Units.val_injective.countable
      have w802905 := w415444.1 y (w943191 w223984)
      have w538570 : {J' | ∃ γ ∈ Γ, J' = v089970 γ y} ⊆ W := fun _ ⟨γ, g, e⟩ => q.inv w.1.1 ⟨γ, g, y, w223984, e⟩
      have w179563 := w.1
      rw [e] at w802905 w179563
      have w413218 : {J' | ∃ γ ∈ Γ, J' = v089970 γ y} ⊆ range fun γ => v089970 γ y := fun _ ⟨γ, _, e⟩ => ⟨γ, e.symm⟩
      refine (countable_range _).mono (Subset.trans (by_contra fun k => ?_) w413218)
      have := ((n1 _ _ _ n).2.2.2.2 _ w802905).2 W w179563 ⟨w538570, k⟩
      rw [← e', d] at this
      exact Nat.not_lt_zero _ this
    have := ((w276988.w356777 (w641148 (j := 14) BN) (S := fun x => x ∈ w915899 φ W ∧ x j = 1) (((w405148 _).trans (Fintype.card_fin r)).trans_le
      (v381367 (rR.trans w491011))) (fun _ x _ x' e h => ⟨w371869 _ _ _ _ e h.1, w180622 (w641148 BN) e h.2⟩) (x := ((t • φ y) j)⁻¹ • t • φ y)
      ⟨⟨y, w223984, _, mul_ne_zero (inv_ne_zero o) t0, smul_smul _ _ _⟩, inv_mul_cancel₀ o⟩).2 ((w130284.image fun y => (φ y j)⁻¹ • φ y).mono (by
        rintro _ ⟨⟨y, a, s, -, rfl⟩, e⟩
        exact ⟨y, a, congrArg (· • φ y) (eq_inv_of_mul_eq_one_left e).symm⟩))).1 (i, ())
    rw [div_eq_inv_mul]
    exact w203318 this (w400815.le.trans (w353047 19 (by decide)))
theorem w580392 (h : v531393) : w075803 := fun n L J M s m w942729 M0 w654583 l =>
  let ⟨r, θ, ζ, a, b, c⟩ := h n L J M s m w942729 M0 w654583 l; ⟨r, θ, ζ, a, b, c, w082701 (D := ⟨n, L, J, m⟩) lv fr ho w357546 w131407 n1 w942729.1 M0 a b c⟩

end w399838.Q.H
