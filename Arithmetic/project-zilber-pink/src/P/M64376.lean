import P.M26497
import P.M02019
import P.M29533
import P.M69756

set_option autoImplicit false
noncomputable section
namespace w399838.F
open w581521 w399838.w558391 MvPolynomial Filter

theorem w270796 (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (ch : v568754.w832119) (nu : v568754.w181703) (w603763 : v568754.w812411) {D : w063846} {M k n c R : ℕ}
    {θ : w295602 D.n ℝ → Fin n → ℂ} {ζ' : ℂ} (M0 : 0 < M) (bs : w240050.w053045 M k θ) (c2 : 2 ≤ c) (w080042 : n * n ≤ R) (w126696 : k * 2 ≤ R)
    (al : w123946 R ζ') (w057762 : ∀ r (G : MvPolynomial (Fin r) ℂ), v071449 c G → ∃ H : MvPolynomial (Option (Fin r)) ℤ, w117227 R H ∧
      ∀ x, aeval (fun o => o.elim ζ' x) H = 0 ↔ eval x G = 0)
    (g2 : ∀ u, (∀ G, v071449 c G → (∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0) →
      ∀ k (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous k → (∀ y ∈ D.X, eval (θ y) P = 0) → eval u P = 0) :
    ∃ (r : ℕ) (θ' : Fin r → w196953 D.L D.y₀ → ℂ), v827334 D.L D.y₀ θ' M R ζ' ∧ w534253 D θ θ' ζ' 2 := by
  classical
  have le : D.w499190 M ≤ D.w499190 1 := fun _ u => v568754.w648609 lv (v568754.v905798 lv u)
  obtain ⟨d, d0, w287158, up, w807418⟩ := v568754.w558391.w622782 lv fr ho le
  obtain ⟨⟨𝒯, b, one⟩, w450000, w085608, -, full⟩ := bs
  obtain ⟨m, hm⟩ : ∃ m : {t : Fin n // {t} ∈ 𝒯} → MvPolynomial (Fin n) ℂ, ∀ p, m p = X p.1 := ⟨_, fun _ => rfl⟩
  have w382937 : ∀ y ∈ D.X, ∃ p, eval (θ y) (m p) ≠ 0 := fun y u => by
    obtain ⟨T, a, z⟩ := b.model.w344779 y u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa [hm] using z⟩
  have mp : ∀ p, (m p).IsHomogeneous 1 ∧ (∀ K, m p ∈ w878349 (Fin n) K) ∧
      (∃ Q, ∀ u, eval u (m p) = (∏ i ∈ {p.1}, u i) * eval u Q) ∧ ∀ u, eval u (m p) ≠ 0 → u ≠ 0 := fun p => by
    rw [hm]
    exact ⟨isHomogeneous_X _ _, fun _ => w183375 _, ⟨1, by simp⟩, fun u h z => h (by simp [z])⟩
  obtain ⟨r, w773159, ⟨e⟩⟩ : ∃ r ≤ R, Nonempty (Fin r ≃ {t : Fin n // {t} ∈ 𝒯} × Fin n) := ⟨_, (Fintype.card_prod _ _).le.trans
    ((Nat.mul_le_mul ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) (Fintype.card_fin n).le).trans w080042),
    ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → MvPolynomial (Fin n) ℂ, ∀ s, μ s = m (e s).1 * X (e s).2 := ⟨_, fun _ => rfl⟩
  have w761889 : ∀ s, (μ s).IsHomogeneous 2 := fun s => by rw [hμ]; exact (mp _).1.mul (isHomogeneous_X _ _)
  have w112315 : ∀ K s, μ s ∈ w878349 (Fin n) K := fun K s => by rw [hμ]; exact mul_mem ((mp _).2.1 K) (w183375 _)
  obtain ⟨g, hg⟩ : ∃ g : {t : Fin n // {t} ∈ 𝒯} → Fin n → Fin r, ∀ p i, e (g p i) = (p, i) := ⟨fun p i => e.symm (p, i), fun _ _ => e.apply_symm_apply _⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : w295602 D.n ℝ → Fin r → ℂ, ∀ y s, Θ y s = eval (θ y) (μ s) := ⟨_, fun _ _ => rfl⟩
  have res : ∀ y (t : ℂ) p, (t • Θ y) ∘ g p = (t * eval (θ y) (m p)) • θ y := fun y t p => funext fun i => by
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, hΘ, hμ, hg, map_mul, eval_X, mul_assoc]
  have w876644 : ∀ y (t : ℂ) p {j} {P : MvPolynomial (Fin n) ℂ}, P.IsHomogeneous j →
      eval (t • Θ y) (rename (g p) P) = (t * eval (θ y) (m p)) ^ j * eval (θ y) P := fun y t p j P h => by
    rw [eval_rename, res, w228282.w145791 h]
  have w236842 : ∀ y P, eval (θ y) (bind₁ μ P) = eval (Θ y) P := fun y P =>
    (w228282.w979088 _ _ _).trans (congrArg (eval · P) (funext fun s => (hΘ y s).symm))
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p, eval (t • Θ y) (rename (g p) (m p)) ≠ 0 := fun y u t t0 => (w382937 y u).imp fun p n =>
    (w876644 y t p (mp p).1).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero t0 n)) n)
  have : ∀ s, ∃ f, w232148 D.L D.y₀ (D.w499190 M) (k * 2) f ∧
      ∀ y F, w012146 D.L D.y₀ y F → f F = Θ y s / d F ^ (k * 2) := fun s => by
    have w357546 : D.w387038 M (k * 2) (Θ · s) := by
      simp only [hΘ]
      exact ⟨v568754.w271985 b.w499379 _, fun γ u y v => (congrArg (eval · (μ s)) (funext fun i => (w085608 i).2 γ u y v)).trans
        ((w228282.w145791 (w761889 s) _ (θ y)).trans (congrArg (· * _) (pow_mul _ _ _).symm))⟩
    obtain ⟨Q, hQ⟩ := (mp (e s).1).2.2.1
    exact w807418 _ _ w357546.1.1 w357546.2 (v568754.w558391.w013419 lv ch nu M0 b (e s).1.2 (v568754.w271985 b.w499379 (Q * X (e s).2)).2 w357546.2 fun y => by
      simp only [hΘ, hμ, map_mul, hQ, mul_assoc])
  choose θ' f1 f2 using this
  have w579066 := fun y F h => pow_ne_zero (k * 2) (d0 y F h)
  have w207706 : ∀ y F, w012146 D.L D.y₀ y F → (θ' · F) = (d F ^ (k * 2))⁻¹ • Θ y := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ v439092 D.L D.y₀ θ' W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Θ y := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (w579066 y F h)), by rw [mul_smul, ← w207706 y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (w287158 y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (w579066 y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (w579066 y F h)]; rfl⟩⟩
  have c1 : ∀ J ∈ D.X, ∀ P, (∀ x ∈ v439092 D.L D.y₀ θ' {J}, eval x P = 0) ↔ ∀ t : ℂ, t ≠ 0 → eval (t • Θ J) P = 0 := fun J u P =>
    ⟨fun h t t0 => h _ ((cn _ _).2 ⟨J, rfl, u, t, t0, rfl⟩), fun h x hx => by
      obtain ⟨_, rfl, -, t, t0, rfl⟩ := (cn _ _).1 hx
      exact h t t0⟩
  have gi : ∀ p, Function.Injective (g p) := fun p i j h => (Prod.ext_iff.1 ((hg p i).symm.trans ((congrArg e h).trans (hg p j)))).2
  choose H2 r2 h2 using fun p => w057762 _ (rename (g p) (m p)) (by rw [hm, rename_X]; exact w913296 (one_le_two.trans c2) _)
  refine ⟨r, θ', ⟨w773159, ⟨_, mul_pos w450000 two_pos, w126696, f1, fun j f hf x hx => ?_⟩, fun h => ?_, fun J a J' a' h => ?_, w728843 al,
    {H | w117227 R H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ' (t • Θ y)) H = 0}, Set.range H2, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun K _ δ V => ⟨?_, ?_⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨p, n⟩ := nz y u t t0
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨P, h, w188036⟩ := full (1 * j + j) φ ⟨(w603763 D _ le).1 ⟨_, a⟩, by
      rw [show k * (1 * j + j) = k * 2 * j by ring]; exact a.2.1⟩
    refine ⟨1 * j, rename (g p) P, rename (g p) (m p) ^ j, h.rename_isHomogeneous, (mp p).1.rename_isHomogeneous.pow j,
      by rw [map_pow]; exact pow_ne_zero _ n, fun J F hF => ?_⟩
    rw [w207706 J F hF, map_pow, w876644 _ _ _ h, w876644 _ _ _ (mp p).1, ← w188036 J hF.1, ← c J F hF, pow_mul (d F) (k * 2) j]
    have w := w579066 J F hF
    generalize d F ^ (k * 2) = v at w ⊢
    generalize eval (θ J) (m p) = a
    obtain ⟨b, rfl⟩ : ∃ b, a = v * b := ⟨_, (mul_inv_cancel_left₀ w a).symm⟩
    rw [inv_mul_cancel_left₀ w]
    ring
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, n⟩ := nz y u t t0
    rw [eval_rename, ← e0] at n
    exact (mp p).2.2.2 _ n rfl
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    obtain ⟨p, n⟩ := w382937 J' a'
    have q := (res J' 1 p).symm.trans ((congrArg (· ∘ g p) e1).trans (res J t p))
    rw [one_mul] at q
    exact (b.sep J a J' a').1 ⟨_, mul_ne_zero (inv_ne_zero n) (left_ne_zero_of_smul
      (q.symm.trans_ne (smul_ne_zero n (b.model.ne J' a')))), by rw [mul_smul, ← q, inv_smul_smul₀ n]⟩
  · rintro _ (h | ⟨i, rfl⟩)
    exacts [h.1, r2 i]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, rfl⟩, (h2 p _).not.2 n⟩⟩
  · rintro ⟨h, _, ⟨p, rfl⟩, n⟩
    replace n : eval (x ∘ g p) (m p) ≠ 0 := (eval_rename _ _ _).symm.trans_ne ((h2 p _).not.1 n)
    replace h : ∀ G, v071449 c G → (∀ y ∈ D.X, ∀ t : ℂ, eval (t • Θ y) G = 0) → eval x G = 0 := fun G a v =>
      let ⟨H, s, e⟩ := w057762 _ G a
      (e x).1 (h H ⟨s, fun y u t _ => (e _).2 (v y u t)⟩)
    obtain ⟨Q, hQ⟩ := (mp p).2.2.1
    obtain ⟨y, u, l, w702372, el⟩ := b.model.image (x ∘ g p) ((mp p).2.2.2 _ n) ⟨_, p.2, left_ne_zero_of_mul ((hQ _).symm.trans_ne n)⟩
      (g2 _ fun G a v => (eval_rename _ _ _).symm.trans (h _ (w807417 (one_le_two.trans c2) (gi p) a) fun y u t => by
        rw [eval_rename, res]; exact w199300 (v y u) _))
    refine ⟨y, u, u, _, div_ne_zero (pow_ne_zero 2 w702372) n, funext fun s => ?_⟩
    have : eval x (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0 := h _
      (by simp only [hμ, hm, map_mul, rename_X]; exact w884111 c2 _ _ _ _) fun y u t => by
        rw [map_sub, map_mul, eval_X, w876644 _ _ _ (mp p).1, w876644 _ _ _ (w761889 s), ← hΘ, Pi.smul_apply, smul_eq_mul]
        ring
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, this, el, w228282.w145791 (w761889 s), hΘ]
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, Q = bind₁ μ (homogeneousComponent n P)}, ?_, Set.ext fun J => and_congr_right fun u =>
      ⟨fun w => ?_, fun w P a => (c1 J u P).2 ((v532100 P _).2 fun n l => (w236842 J _).symm.trans (w _ ⟨P, a, n, l, rfl⟩))⟩⟩ <;>
      rintro _ ⟨P, a, n, l, rfl⟩
    · exact ⟨⟨_, Nat.mul_le_mul_left _ (l.trans (Nat.cast_le.1 (h P a).1)), (homogeneousComponent_isHomogeneous n P).aeval _ w761889⟩,
        w310772.1 (w077279 (w564706 n (w310772.2 (h P a).2)) (w112315 K))⟩
    · exact (w236842 J _).trans ((v532100 P _).1 ((c1 J u P).1 (w P a)) n l)
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ p, Q = rename (g p) P}, ?_, Set.ext fun J => and_congr_right fun u => ⟨fun w => ?_, fun w P a => ?_⟩⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, l, v⟩, o⟩ := h P a
      exact ⟨Nat.cast_le.2 (v.rename_isHomogeneous.totalDegree_le.trans (l.trans (Nat.le_mul_of_pos_left δ two_pos))),
        w310772.1 (w399633 _ (w310772.2 o))⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      exact (c1 J u _).2 fun t _ => (w876644 _ _ _ v).trans (mul_eq_zero_of_right _ (w P a))
    · obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      obtain ⟨p, q⟩ := w382937 J u
      exact (mul_eq_zero.1 ((w876644 J 1 p v).symm.trans ((c1 J u _).1 (w _ ⟨P, a, p, rfl⟩) 1 one_ne_zero))).resolve_left
        (pow_ne_zero _ (mul_ne_zero one_ne_zero q))

attribute [local irreducible] A
theorem w066042 (D : w063846) : w271790 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.v804134 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [w343542, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem w492387 {G : ℕ → ℕ} {S : w911996} (nm : w451509 G S) {D : w063846} {M R : ℕ} (sd : w224615 D R) (l : v080436 M R) :
    w671894 (G R) (w547025 D.X ((S.C D).θ M) ((S.C D).θ M)) := by
  have w588463 : 1 ≤ R := l.1.trans_le l.2.2
  have z : w123946 R (0 : ℝ) := w923847 (n := 0) w588463 zero_le_one Int.cast_zero.symm
  have d := nm.w779923 D D 1 0 M M R sd sd l l (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [w923847 (n := 1) w588463 le_rfl Int.cast_one.symm, w923847 (n := 0) w588463 zero_le_one Int.cast_zero.symm]) (fun _ => z) (w066042 D)
  simpa only [w343542, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem w474077 {K α : Type} [Field K] [v405338 K α] {T : w385834 K} {S : T.W → α → Prop} {b c : ℕ} (h : w108942 T b S) (l : b ≤ c) : w108942 T c S :=
  fun w a w' a' e => h w a w' a' fun P Q p q => e P Q (w456392 p l) (w456392 q l)
theorem v930599 {K α β : Type} [Field K] [v405338 K α] [v405338 K β] {b : ℕ} (l : 1 ≤ b) : w704041 K b fun a : α × β => (a.2, a.2) := by
  rintro (j | j) <;> refine ⟨X (.inr j), w913296 l _, fun a => ?_⟩ <;> rw [ev, eval_X] <;> rfl
theorem w466768 (w613781 : K.w316072 ℂ) (w001567 : K.w660895) {α : Type} {Y : Set α} {n b b₀ : ℕ} {θ : α → Fin n → ℂ} (B : w524132 b) (f : b₀ ≤ b)
    (r1 : n ≤ b) (d : w671894 b₀ (w547025 Y θ θ)) (u : Fin n → ℂ)
    (hu : ∀ G, v071449 (A 11 b) G → (∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0)
    (j : ℕ) (P : MvPolynomial (Fin n) ℂ) (p : P.IsHomogeneous j) (v : ∀ y ∈ Y, eval (θ y) P = 0) : eval u P = 0 := by
  have c0 : v811181 ℂ Unit = 0 := by
    unfold v811181
    exact (Fintype.card_congr (β := Empty) (Equiv.refl _)).trans (by simp)
  have c1 : v811181 ℂ (Unit × (Fin n → ℂ)) = n := by
    unfold v811181
    exact (Fintype.card_congr (β := (Empty ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have c2 : v811181 ℂ ((Fin n → ℂ) × (Fin n → ℂ)) = n + n := by
    unfold v811181
    exact (Fintype.card_congr (β := (Fin n × Unit ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have d0 : w671894 (A 1 b) (w547025 Y θ θ) := w474077 d (w693945.v381367 f)
  have q : w704041 ℂ (A 1 b) fun a : Unit × (Fin n → ℂ) => (a.2, a.2) := v930599 (w693945.w220534 B (by decide))
  have d' : w671894 (A 1 (A 1 b)) fun a : Unit × (Fin n → ℂ) => w547025 Y θ θ (a.2, a.2) :=
    (w613781 _ _ (A 1 b) (w693945.w641148 B) (c1.le.trans (w693945.v381367 r1)) (c2.le.trans (w693945.ad (j := 0) B (w693945.v381367 r1) (w693945.v381367 r1)))).2.2.2.2.2.2
      w864701 _ _ q d0
  have I : vanishingIdeal ℂ {x | w547025 Y θ θ (x, x)} =
      Ideal.span {G ∈ vanishingIdeal ℂ {x | w547025 Y θ θ (x, x)} | v071449 (A 9 (A 1 (A 1 b))) G} :=
    ((w001567 Unit (Fin n) _ _ () (w693945.w641148 (w693945.w641148 B)) (c0.le.trans (Nat.zero_le _))
      ((Fintype.card_fin n).le.trans (w693945.v381367 (w693945.v381367 r1))) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  rw [w693945.w400815, w693945.w400815] at I
  have mem : ∀ P, P ∈ vanishingIdeal ℂ {x | w547025 Y θ θ (x, x)} ↔ ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) P = 0 := fun P =>
    ⟨fun h y u s s0 => h _ ⟨y, u, s, s, s0, s0, rfl⟩, fun h x ⟨y, u, s, _, s0, _, e⟩ =>
      (congrArg (eval · P) (congrArg Prod.fst e)).trans (h y u s s0)⟩
  exact (Ideal.span_le (I := RingHom.ker (eval u))).2 (fun G q => hu G q.2 ((mem G).1 q.1))
    (I.le ((mem P).2 fun y w s _ => (w228282.w145791 p s _).trans (mul_eq_zero_of_right _ (v y w))))
theorem w832074 (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (ch : v568754.w832119) (nu : v568754.w181703) (w603763 : v568754.w812411) (w085240 : K.w061500) (fl : K.w663842)
    (w613781 : K.w316072 ℂ) (w001567 : K.w660895) (F : ℕ → ℕ) (g : w886645 F) : w399838.w937554 (w733626 F) := fun D C M R sd w597550 l => by
  obtain ⟨S, nm, rfl, -⟩ := w597550.v956908 w597550
  obtain ⟨r1, ⟨k, w456038, bs⟩, -, w617143, -⟩ := nm.nm D M R sd l
  have d := w492387 nm sd l
  have f := g.w085608 R
  have B : w524132 (F R) := le_trans (w693945.w641148 (j := 9) sd.1) (g.le R)
  have N : A (15 + 1) (F R) ≤ w733626 F R := w693945.w620359 g.tow265480 (by decide)
  generalize w042989 R = b₀ at d f r1 w456038 w617143
  generalize w733626 F R = R' at N ⊢
  generalize F R = b at f B N
  replace r1 := r1.trans f
  obtain ⟨-, -, ζ', a1, -, a2, a3, -⟩ := fl (A 11 b) {z | w123946 (A 11 b) z} (w693945.w641148 B) fun _ h => h
  have e : A 1 (A 11 b) ≤ A 14 b := w693945.w400815.le.trans (w693945.w743159 (by decide))
  obtain ⟨r, θ', h⟩ := w270796 lv fr ho ch nu w603763 l.1 bs (w693945.w220534 (j := 11) B (by decide)) ((w693945.v665522 B (w693945.v381367 r1) (w693945.v381367 r1)).trans N)
    ((w693945.v665522 B (w693945.v381367 (w456038.trans f)) (w693945.w220534 B (by decide))).trans N) (w203318 a1 ((w693945.up e).trans N))
    (fun _ _ => w057762 w085240 a3 ((w693945.ad B (w693945.up e) (w693945.w743159 (by decide))).trans N) ((w693945.v665522 B (w693945.w249014 B e) (w693945.up e)).trans N))
    (w466768 w613781 w001567 B f r1 d)
  exact ⟨_, (w693945.w220534 B (by decide)).trans N, r, θ', ζ', a2.ge (IntermediateField.subset_adjoin _ _ (w203318 w617143 (w693945.v381367 f))), h⟩
end w399838.F
