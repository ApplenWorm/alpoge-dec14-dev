import P.M29972
import P.M65531
import P.M13960
import P.M41000

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.Z.w328453
open Matrix MvPolynomial Function Filter Topology
open w810138.F (w340002 w071643)
variable {K : Type} [Field K] [CharZero K] {s : ℕ} {δ : Fin s → Derivation ℚ K K} {L L₀ : Set K} {w : Fin s → K} {n : ℕ}
lemma w612853 {κ : Type} [Finite κ] (e : κ → K) (I : Fin s → κ) (h : AlgebraicIndependent ℚ (e ∘ I)) :
    ∃ δ : Fin s → Derivation ℚ K K, v568754 δ (Set.range e ∪ Set.range e⁻¹) (e ∘ I) := by
  classical
  choose δ hδ using fun a => w228282.K.w463765 ℚ K _ _ h ((1 : Matrix (Fin s) (Fin s) K) a)
  exact ⟨δ, (Set.finite_range _).union (Set.finite_range _), by
    rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩); exacts [.inr ⟨c, rfl⟩, .inl ⟨c, (inv_inv _).symm⟩], fun a => .inl ⟨_, rfl⟩, Matrix.ext hδ⟩
lemma w300491.v454453 {F : Type} [Field F] [CharZero F] {y : L → F} (h : w300491 y) (a b c : L) (k e m : ℕ) :
    ev y (a.1 ^ k * b.1 ^ e * c.1 ^ m) = y a ^ k * y b ^ e * y c ^ m := by
  have := h.w455305 (X a ^ k * X b ^ e * X c ^ m)
  rwa [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, aeval_X, aeval_X, aeval_X, aeval_X,
    aeval_X, aeval_X] at this
variable [Fintype L] {ι : Type} [Fintype ι] (j : K →+* ℂ)
lemma w075368 (p1 : w810138.F.w047994) (w425014 : w521597) (ib : w063370) (S : v568754 δ L₀ w) (hL : w046264 δ L₀ (n + 1) ⊆ L) (u : ι → L) {c₀ : ι}
    (u0 : (u c₀).1 = 1) {g : MvPolynomial L ℂ} {f : (L → ℂ) → ℂ} {C : ℝ} {k e e' a : ℕ} (C0 : 0 ≤ C) (w586492 : eval (fun a : L => j a) g ≠ 0)
    (nz : ∀ b ∉ w071643 w340002 fun a : L => j a, ∃ y ∈ w249891 fun a : L => j a, eval y b ≠ 0 ∧ f y ≠ 0)
    (H : ∀ y ∈ w249891 fun a : L => j a, eval y g ≠ 0 → (∃ F, AnalyticAt ℂ F y ∧ ∀ᶠ y' in 𝓝 y, y' ∈ w249891 (fun a : L => j a) → f y' = F y') ∧
      ∃ x, Top δ L₀ (w340883 y) n x ∧ ∀ c (x₁ : Fin s → K) (B : ℝ), 1 ≤ B → (∀ a, x₁ a ∈ L₀ ∧ w340883 y (x₁ a) ≤ B) →
        ‖f y‖ * w340883 y (u c) ^ k * w340883 y (w218667 δ x₁) ^ e ≤ C * B ^ e' * w340883 y (w218667 δ x) ^ a) :
    ∃ A ∉ w071643 w340002 fun a : L => j a, ∃ b ∉ w071643 w340002 fun a : L => j a,
      (∀ y ∈ w249891 fun a : L => j a, eval y b ≠ 0 → ‖eval y A / eval y b‖ ≤ C * (1 + ‖y‖) ^ (e' + a)) ∧
      ∀ (R : Set L) (x x₁ : Fin s → L) c (p q : L), v364617 δ L₀ n (Subtype.val '' R) (x ·) (x₁ ·) → p.1 = w218667 δ (x₁ ·) →
        q.1 = (w218667 δ (x ·))⁻¹ → ∃ Q, w399838.Z.w387077 (fun a : L => j a) (A * (X (u c) ^ k * X p ^ e * X q ^ a)) b R Q := by
  classical
  have pr := (p1 L w340002 fun a => j a).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have r1 : ∀ q ∈ w046264 δ L₀ (n + 1), q ∈ w682062 L := fun q c => w672670 (hL c)
  have le : ∀ y ∈ w249891 fun a : L => j a, ∀ q ∈ L, w340883 y q ≤ 1 + ‖y‖ := fun y hy q hq =>
    (congrArg norm ((w809121 j hy).val ⟨q, hq⟩)).trans_le ((norm_le_pi_norm y _).trans (le_add_of_nonneg_left zero_le_one))
  have w779923 : ∀ y ∈ w249891 fun a : L => j a, eval y g ≠ 0 → ‖f y‖ ≤ C * (1 + ‖y‖) ^ (e' + a) := fun y hy g1 => by
    obtain ⟨x, t, w236842⟩ := (H y hy g1).2
    have V := (w809121 j hy).w161593 (NormedField.toAbsoluteValue ℂ)
    have := w236842 c₀ w _ (le_add_of_nonneg_right (norm_nonneg y)) fun a => ⟨S.mem a, le y hy _ (hL (S.mem' _ a))⟩
    rw [u0, S.v122109, show w340883 y 1 = 1 from V.one, one_pow, one_pow, mul_one, mul_one] at this
    rw [pow_add, ← mul_assoc]
    exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.nn _) (le y hy _ (hL (S.w588131 fun a => (t.1 a).1))) a)
      (by positivity))
  obtain ⟨A, b, w277002, hb⟩ := w425014 L _ g f (e' + a) C pr (w642866 w748587 w586492) fun y hy g1 => ⟨w779923 y hy g1, (H y hy g1).1⟩
  refine ⟨A, ?_, b, w277002, fun y hy w747348 => (hb y hy w747348).2 ▸ w779923 y hy (hb y hy w747348).1, fun R x' x₁ c p q o hp hq =>
    ib L _ _ b R pr w277002 fun B => ⟨C * max 1 B ^ e' * max 1 B ^ a, fun y hy w747348 hB => ?_⟩⟩
  · obtain ⟨y, hy, w747348, f1⟩ := nz b w277002
    exact w642866 hy fun c => f1 (by rw [(hb y hy w747348).2, c, zero_div])
  obtain ⟨x, w370229, w236842⟩ := (H y hy (hb y hy w747348).1).2
  have pt := w809121 j hy
  have V := pt.w161593 (NormedField.toAbsoluteValue ℂ)
  have hB' : ∀ q ∈ Subtype.val '' R, w340883 y q ≤ max 1 B := by
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg norm (pt.val q)).trans_le ((hB q hq).trans (le_max_right _ _))
  obtain ⟨f1, f2⟩ := S.w178583 V r1 (fun a => x a ∉ Subtype.val '' R) fun a => (w370229.1 a).1
  have w207706 := hB' _ (o.w382937 _ fun a => ⟨f1 a, by split_ifs with c; exacts [c, o.sg _ (w370229.1 a).1 c]⟩)
  rw [div_eq_mul_inv, show w340883 y _ = _ from V.mul _ (r1 _ (S.w588131 f1)) _ (r1 _ (S.inv' _ _ (S.w588131 fun a => (o.m a).1)))] at w207706
  have w816711 := (mul_le_mul_of_nonneg_right (f2.trans_le (mul_le_of_le_one_left (V.nn _) (Finset.prod_le_one₀
    (fun a _ => by split_ifs <;> positivity) fun a _ => by
      split_ifs; exacts [le_rfl, pow_le_one₀ (V.nn _) (w370229.1 a).2]))) (V.nn _)).trans w207706
  rw [map_mul, mul_div_right_comm, ← (hb y hy w747348).2]
  simp only [map_mul, map_pow, eval_X, norm_mul, norm_pow, ← mul_assoc]
  rw [← pt.val p, ← pt.val q, ← pt.val (u c), hp, hq]
  refine (mul_le_mul_of_nonneg_right (w236842 c _ _ (le_max_left 1 B) fun a => ⟨(o.m a).2.1, hB' _ (o.m a).2.2⟩)
    (pow_nonneg (norm_nonneg _) a)).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (V.nn _) (norm_nonneg _)) w816711 a) (by positivity)
end w581521.Z.w328453

namespace w399838.Z.w260728
open w581521 w581521.Z w581521.H MvPolynomial
open w810138.F (w340002 w071643)
open w810138.w250134 (w418758)
variable {κ σ : Type} {η : κ → ℂ} {R : ℕ}
theorem v159054 [Finite κ] (pr : (w071643 w340002 η).IsPrime) {a b a' b' : MvPolynomial κ ℂ} {S Q} (n : b ∉ w071643 w340002 η)
    (e : a * b' - a' * b ∈ w071643 w340002 η) (h : w387077 η a b S Q) : w387077 η a' b' S Q := by
  refine ⟨h.1, fun y hy w747348 => ?_⟩
  obtain ⟨W, N, k⟩ : ∃ (W : MvPolynomial κ ℂ) (N : ℕ), ∀ x : κ → ℂ, eval x b' ≠ 0 →
      eval x W = eval x b' ^ N * Q.eval₂ (eval fun j : S => x j) (eval x a' / eval x b') := by
    refine ⟨((Q.map (rename Subtype.val).toRingHom).scaleRoots b').eval a', (Q.map (rename Subtype.val).toRingHom).natDegree, fun x u => ?_⟩
    have := Polynomial.scaleRoots_eval₂_mul (p := Q.map (rename (Subtype.val : S → κ)).toRingHom) (eval x) (eval x a' / eval x b') b'
    rw [mul_div_cancel₀ _ u, Polynomial.eval₂_hom, Polynomial.eval₂_map] at this
    exact this.trans (congrArg (_ * Q.eval₂ · _) (RingHom.ext fun P => eval_rename _ _ P))
  have m : b * (b' * W) ∈ w071643 w340002 η := by
    rw [← pr.radical, ← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
    refine mem_vanishingIdeal_iff.2 fun x hx => show eval x _ = 0 from by_contra fun c => ?_
    rw [map_mul, map_mul, mul_eq_zero, mul_eq_zero, not_or, not_or] at c
    have v : eval x (a * b' - a' * b) = 0 := hx _ e
    rw [map_sub, map_mul, map_mul, sub_eq_zero, ← div_eq_div_iff c.1 c.2.1] at v
    exact c.2.2 (by rw [k x c.2.1, ← v, h.2 x hx c.1, mul_zero])
  have v : eval y (b' * W) = 0 := hy _ ((pr.mem_or_mem m).resolve_left n)
  rw [map_mul, k y w747348] at v
  exact (mul_eq_zero.1 ((mul_eq_zero.1 v).resolve_left w747348)).resolve_left (pow_ne_zero _ w747348)
theorem w053718 (x : σ → ℂ) (P : MvPolynomial σ ℤ) : eval x (map (algebraMap ℤ ℂ) P) = aeval x P := eval_map _ _ _
theorem w888700 {P : MvPolynomial σ ℤ} (h : v071449 R P) : v071449 R (map (algebraMap ℤ ℂ) P) :=
  ⟨le_trans (Finset.sup_mono (support_map_subset _ _)) h.1, fun m => by rw [coeff_map]; exact K.P.w174985 _ (h.2 m)⟩
theorem w973183 {k : w870640} (x : σ → k) (P : MvPolynomial σ ℤ) : ((aeval x P : k) : ℂ) = aeval (fun i => (x i : ℂ)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*]
attribute [local irreducible] A
variable (b : w524132 R)
include b
theorem v952775 {m i e s t E : ℕ} (l : m + i + e ≤ R) (l' : s ≤ R) (hE : E = 3 ^ i * e) (ht : t = 2 * E * s + s + 1) :
    t * i + 1 + (2 * s * E + (m * t + E)) + (t + E + (m * t + E)) ≤ A 1 R := by
  subst ht hE
  have : K.w219439 (K.w407511 b) m 0 := ⟨show m ≤ R by omega⟩
  have : K.w219439 (K.w407511 b) i 0 := ⟨show i ≤ R by omega⟩
  have : K.w219439 (K.w407511 b) e 0 := ⟨show e ≤ R by omega⟩
  have : K.w219439 (K.w407511 b) s 0 := ⟨l'⟩
  exact K.w294069 b _
theorem v715385 : R + R + R + R ≤ A 1 R := K.w294069 b _
variable [Fintype σ]
theorem w074208 (n : Fintype.card σ ≤ R) {p : Set σ × σ × σ × σ → Prop} [Fintype {u // p u}] : Fintype.card {u // p u} ≤ A 1 R := by
  classical
  have : K.w219439 (K.w407511 b) (Fintype.card σ) 0 := ⟨n⟩
  refine (Fintype.card_subtype_le p).trans ?_
  simp only [Fintype.card_prod, Fintype.card_set]
  exact K.w294069 b _
variable (s1 : w810138.w250134.w047994)
include s1
theorem w751541 {P : MvPolynomial σ ℤ} {D B : ℕ} (h : w418758 P D B) (d : D ≤ R) (l : B ≤ R) : v071449 R (map (algebraMap ℤ ℂ) P) :=
  w888700 ⟨(s1 σ P D B h).1.trans d, fun m => w060607.w511838 (K := ℤ) (c := P.coeff m)
    (by exact_mod_cast ((s1 σ P D B h).2 m).trans (Nat.cast_le.2 l)) (K.P.v224196 b)⟩
theorem w229669 (x y z : σ) {i j k : ℕ} (l : i + j + k ≤ R) : v071449 R (X x ^ i * X y ^ j * X z ^ k : MvPolynomial σ ℂ) := by
  have := w751541 b s1 (P := X x ^ i * X y ^ j * X z ^ k) (B := 1) (fun t ρ p u => by
    have : 0 ≤ ρ := zero_le_one.trans p
    simp only [map_mul, map_pow, aeval_X, norm_mul, norm_pow, pow_add, Nat.cast_one, one_mul]
    gcongr <;> exact u _) l (K.P.v224196 b)
  simpa only [map_mul, map_pow, map_X] using this
theorem w576575 (w624511 : w810138.w250134.w645496) {Q : MvPolynomial κ ℤ} (h : w418758 Q R (2 ^ R)) (f : κ → σ) (c : κ) :
    v071449 (A 1 R) (map (algebraMap ℤ ℂ) (rename f (pderiv c Q))) :=
  w751541 (w367014 b (w214441 1 R)) s1 (B := 2 ^ R * 2 ^ R) (fun t ρ p u => by
    rw [aeval_rename]; push_cast; exact (w624511 _ _ _ _ c).1 h _ ρ p fun i => u _) (w214441 1 R) (K.w294069 b _)
end w399838.Z.w260728

namespace w399838.Z.w260728
open w581521 w581521.Z w581521.H Matrix MvPolynomial
open w810138.F (w340002 w071643)
open w810138.w250134 (w418758 Indep)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
open Height (logHeight logHeight₁)
open w328453 (v568754 w046264 w218667 w122443)
attribute [local irreducible] A
theorem top (h0 : w228282.w642562.v019152) (w733344 : w646023) {k : w870640} [NumberField k] {ι : Type} [Fintype ι] {s n R t E a m : ℕ}
    {δ : Fin s → Derivation ℚ ℂ ℂ} {L L₀ : Set ℂ} [Fintype L] {I : Fin s → L} (S : v568754 δ L₀ (Subtype.val ∘ I)) (hL : w046264 δ L₀ (n + 1) ⊆ L)
    (u : ι → L) {c₀ : ι} (u0 : (u c₀).1 = 1) {Y : L → k} (hx : (fun q => (Y q : ℂ)) ∈ w249891 fun a : L => RingHom.id ℂ a)
    (hI : ∀ a, I a ∈ Set.range u) {Q : L → MvPolynomial (Option (Fin s)) ℤ} (hQ : ∀ q, w418758 (Q q) R (2 ^ R) ∧
      aeval (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q) = 0 ∧ aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv none (Q q)) ≠ 0)
    {z : k} (z0 : z ≠ 0) (ht : t = 2 * E * s + s + 1) (b : w524132 R) (l : s + Fintype.card L + a + m ≤ R) (ind : Indep (Y ∘ I) (A 4 R))
    (H : ∀ (v : AbsoluteValue k ℝ) (τ : ℝ), 0 ≤ τ → (∀ p q, v (p + q) ≤ Real.exp τ * max (v p) (v q)) → ∀ (x x₁ : Fin s → L) c (p q : L),
      w328453.v364617 δ L₀ n (Subtype.val '' {q | v (Y q) ≤ 1}) (x ·) (x₁ ·) → p.1 = w218667 δ (x₁ ·) → q.1 = (w218667 δ (x ·))⁻¹ →
        v (z * (Y (u c) ^ t * Y p ^ E * Y q ^ a)) ≤ Real.exp (m * τ)) :
    w958879 (fun c => (Y (u c) : ℂ)) ≤ A 4 R * (w909225 k + finrank ℚ k) := by
  classical
  have pt : w328453.w300491 Y := fun P hP => k.val.injective ((w228282.w642562.w468006 k.val Y P).symm.trans (w328453.w809121 (RingHom.id ℂ) hx P hP))
  have w174531 : ∀ P : MvPolynomial L ℤ, aeval Subtype.val P = 0 → aeval Y P = 0 := fun P e => Subtype.ext ((w973183 Y P).trans (w068788 hx P e))
  let D : Option (Fin s) → L → k := fun c q => aeval (fun o : Option _ => o.elim (Y q) (Y ∘ I)) (pderiv c (Q q))
  have de : ∀ c (q : L), q.1 ∈ w046264 δ L₀ n → w328453.ev Y (δ c q) = -D (some c) q / D none q := fun c q h => by
    have := w174531 (X ⟨_, hL (S.w547637 h c)⟩ * rename (fun o : Option _ => o.elim q I) (pderiv none (Q q)) +
      rename (fun o : Option _ => o.elim q I) (pderiv (some c) (Q q))) (by
        have := w308390.v113546 (d := δ c) (fun o : Option _ => o.elim q.1 (Subtype.val ∘ I)) (Q q)
        have e : ∀ b, δ c ((Subtype.val ∘ I) b) = if c = b then 1 else 0 := fun b => (congrFun₂ S.dual c b).trans one_apply
        rw [(hQ q).2.1, map_zero, Fintype.sum_option] at this
        simp only [Option.elim_some, Option.elim_none, e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
        rw [map_add, map_mul, w788286, w788286, aeval_X, mul_comm]; exact this.symm)
    rw [map_add, map_mul, w788286, w788286, aeval_X] at this
    exact (pt.val ⟨_, hL (S.w547637 h c)⟩).trans (eq_div_of_mul_eq (hQ q).2.2 (eq_neg_of_add_eq_zero_left this))
  let x : ∀ b, w122443 ι (s := s) b → k := Option.rec (fun c => Y (u c)) fun b => ![b.elim z fun a => Y (I a), b.elim z fun _ => 1]
  have w223984 : Y (u c₀) = 1 := by rw [← pt.val, u0]; simpa using pt.w455305 1
  have w106960 : ∀ b, x b ≠ 0 := by
    rintro (_ | _ | a) c
    exacts [one_ne_zero (w223984.symm.trans (congrFun c c₀)), z0 (congrFun c (0 : Fin 2)), one_ne_zero (congrFun c (1 : Fin 2))]
  have key := w733344 k s R a m L _ (w122443 ι) (Y ∘ I) Y (fun c q => -D (some c) q / D none q) Q x
    (fun b => b.elim t fun b => b.elim 1 fun _ => -(2 * E)) b l
    (fun q => ⟨(hQ q).1, (w788286 Y q _).symm.trans (w174531 _ ((w788286 _ q _).trans (hQ q).2.1)), (hQ q).2.2, fun c =>
      (congrArg (· + _) (div_mul_cancel₀ _ (hQ q).2.2)).trans (neg_add_cancel _)⟩) ind w106960 fun v τ t0 w573381 => by
      obtain ⟨y, w223984, y2, w501625⟩ := w328453.w926460 S hL pt u u0 v z0 (E := m * τ) (t := t) (e := E) (a := a) (r := 1) fun y y₁ c o => by
        have := H v τ t0 w573381 y y₁ c ⟨_, hL (S.w588131 fun a => w328453.mono (Nat.zero_le _) (o.m a).2.1)⟩
          ⟨_, hL (S.inv' _ _ (S.w588131 fun a => (o.m a).1))⟩ o rfl rfl
        rw [← pt.v454453] at this
        rwa [pow_one]
      have e : w328453.ev Y (w218667 δ (y ·)) = (of fun a b => -D (some a) (y b) / D none (y b)).det :=
        (pt.det fun a b => w328453.w672670 (hL (S.w547637 (w223984 b).1 a))).trans (congrArg det (Matrix.ext fun a b => de a _ (w223984 b).1))
      have w617143 : ∀ b, Real.posLog (v (Y (y b))) = 0 := fun b =>
        (Real.posLog_eq_zero_iff _).2 ((abs_of_nonneg (v.nonneg _)).trans_le (w223984 b).2)
      have s1 : ∀ b, ⨆ c, v (x (some b) c) = _ := fun b => w328453.w033010 v _ _
      refine ⟨y, e ▸ y2, ?_⟩
      simp only [e, Function.comp_apply, pt.val, Nat.cast_one, one_mul, mul_one] at w501625
      simp only [Fintype.sum_option, s1, w617143, Option.elim_some, Option.elim_none, max_self, map_one, mul_zero, Finset.sum_const_zero, sub_zero]
      push_cast
      rw [one_mul]
      exact w501625
  have a1 := Height.logHeight_nonneg (x (some none))
  have a2 : ∀ a, logHeight (x (some (some a))) ≤ logHeight (x none) := fun a => by
    obtain ⟨c, hc⟩ := hI a
    exact (congrArg (logHeight (ι := Fin 2)) (funext (Fin.forall_fin_two.2 ⟨congrArg Y hc.symm, w223984.symm⟩))).trans_le
      (Height.logHeight_comp_le ![c, c₀] fun c => Y (u c))
  have a3 : ∑ a, logHeight (x (some (some a))) ≤ s * logHeight (x none) :=
    (Finset.sum_le_card_nsmul _ _ _ fun a _ => a2 a).trans_eq (by simp)
  have w560602 : ∑ c, logHeight₁ ((Y ∘ I) c) = ∑ a, logHeight (x (some (some a))) :=
    Finset.sum_congr rfl fun a _ => Height.logHeight₁_eq_logHeight _
  rw [w560602, ht] at key
  simp only [Fintype.sum_option, Option.elim_some, Option.elim_none, ← Finset.mul_sum] at key
  push_cast at key
  refine (w228282.w642562.w605458 h0 (w106960 none)).trans_le ((div_le_iff₀ (Nat.cast_pos.2 Module.finrank_pos)).2 ?_)
  linarith [mul_le_mul_of_nonneg_left a3 E.cast_nonneg]
end w399838.Z.w260728
