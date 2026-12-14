import P.M88452
import P.M93557
import P.M36006
import P.M44305

set_option autoImplicit false
noncomputable section
namespace w837530.w589179
open w810138 w228282.w018871 MvPolynomial w056784
open w299695 (E w409063 Le v791119 w938564 w633640 w042895)
open w228282.v542856 (w042137)
open w810138.F (w357546)
attribute [local irreducible] w299695.E w399838.A
variable {P κ : Type} [Fintype κ] {j : ℕ} {Y V : Set P} {𝒯 : Finset (Finset κ)} {θ : P → κ → ℂ}

theorem w785747 (G : w228282.w486896) (fx : w409063) (w113447 : w697402) (p1 : w250134.w047994) (w097175 : F.v827334 Y θ 𝒯) (hV : F.w989219 Y (w357546 θ) V) {R v e w : ℕ}
    (ev : F.dim Y (w357546 θ) V = v) (hd : w992178 θ v e V) (w595790 : w299695.w524132 R) (hw : Fintype.card κ * (e + 1) ^ (v + 1) + j * v ≤ w)
    (c1 : w + 2 + j * Fintype.card κ ≤ R) (c2 : (e + 1) ^ (v + 1) ≤ R) (w915672 : 1 + (v + 1) * e ≤ R) (w905775 : 1 + j ≤ R)
    (cc : Fin (w + 2) → Fin j → κ) : ∃ H : MvPolynomial (Fin (w + 2)) ℤ, H ≠ 0 ∧ w720778 (E 2 R) H ∧ (∃ k, H.IsHomogeneous k) ∧
      ∀ p ∈ w043532 j V, aeval (w857491 θ p ∘ cc) H = 0 := by
  subst ev
  obtain ⟨-, c₀, I, w747348, w583709⟩ := v072991 G w097175 hV hd
  obtain ⟨w942810, w524794⟩ := w898034 w097175 j
  choose f f1 f2 w207706 using w583709
  choose y hy using f2
  have nd : ∀ c, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (e + 1) ∧ (∃ T ∈ V, eval (θ T) Q ≠ 0) ∧ ∀ T, eval (θ T) Q ≠ 0 →
      θ T c₀ ≠ 0 ∧ f c (fun o => o.elim (y c none) fun l => F.v343061 θ c₀ T (I l)) ≠ 0 := fun c => by
    have e1 : ∀ {σ : Type} (g : _ → σ), v499387 e fun x : σ → ℂ => f c fun o => o.elim (y c none) fun l => x (g l) := fun g => by
      obtain ⟨R, a, b⟩ := (f1 c).v121055 (fun o => o.elim (.inl (y c none)) fun l => .inr (g l))
      exact ⟨R, a, fun x => (congrArg (f c) (funext fun o => by cases o <;> rfl)).trans (b x)⟩
    obtain ⟨Q, w087246, w105579⟩ := (e1 I).hom c₀
    obtain ⟨T, t1, t2, w823203⟩ := w747348 _ _ (e1 id) ⟨fun l => y c (some l), fun z => hy c
      ((congrArg (f c) (funext fun o => by cases o <;> rfl)).trans z)⟩
    exact ⟨Q, w087246, ⟨T, t1, fun z => w823203 ((w105579 _).1 z t2)⟩, fun T z => Classical.not_imp.1 fun u => z ((w105579 _).2 u)⟩
  choose Q w087246 w105579 w358612 using nd
  obtain ⟨s, -, hs⟩ := w529452 (Fin (w + 2)) (E 2 R)
  obtain ⟨p, m, g⟩ := gen w524794 fx (w537607 w097175 fun _ => hV)
    (𝒮 := (Set.range fun x : Fin j × κ => Set.univ.pi fun l => {z ∈ Y | l = x.1 → eval (θ z) (Q x.2) = 0}) ∪
      (fun H => {p ∈ w043532 j Y | True → eval (w857491 θ p) (rename cc (map (Int.castRingHom ℂ) H)) = 0}) ''
        {H | H ∈ s ∧ ∃ k, H.IsHomogeneous k})
    ((Set.countable_range _).union ((s.countable_toSet.mono fun _ a => a.1).image _)) (by
      rintro _ (⟨x, rfl⟩ | ⟨H, ⟨-, k, h⟩, rfl⟩)
      exacts [w645856 w097175 fun l => w131620 θ (w087246 _) _, w131620 _ (h.map _).rename_isHomogeneous _])
  have w117776 := fun i => w042137 hV.1 (m i trivial)
  have nz : ∀ i c, eval (θ (p i)) (Q c) ≠ 0 := fun i c z =>
    let ⟨T, t1, t2⟩ := w105579 c
    t2 ((g _ (Or.inl ⟨(i, c), rfl⟩) (fun l _ => ⟨w117776 l, fun u => u ▸ z⟩) (a := fun _ => T) (fun _ _ => t1) i trivial).2 rfl)
  have n0 := fun i => (w358612 c₀ _ (nz i c₀)).1
  obtain ⟨H, h0, h1, h2, h3⟩ := v477196 w113447 G.f.w514454 p1 w595790 f1 (fun c => y c none) I hw c1 c2 w915672 w905775 (y := fun i => F.v343061 θ c₀ (p i))
    (fun i c => ⟨w207706 c _ (m i trivial) (n0 i), (w358612 c _ (nz i c)).2⟩) cc (∏ i, θ (p i) c₀)
  have ev : ∀ q : Fin j → P, eval (w857491 θ q) (rename cc (map (Int.castRingHom ℂ) H)) = aeval (w857491 θ q ∘ cc) H := fun q =>
    (eval_rename _ _ _).trans (w182879 _ _)
  refine ⟨H, h0, h1, h2, fun q hq => (ev q).symm.trans ((g _ (Or.inr ⟨H, ⟨hs H h1, h2⟩, rfl⟩)
    ⟨fun i _ => w117776 i, fun _ => (ev p).trans ((congrArg (aeval · H) (funext fun l => ?_)).trans h3)⟩ hq).2 trivial)⟩
  change ∏ i, θ (p i) (cc l i) = (∏ i, θ (p i) c₀) * ∏ i, θ (p i) (cc l i) / θ (p i) c₀
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ (n0 i)).symm

theorem v537254 (fx : w409063) (w097175 : F.v827334 Y θ 𝒯) {w060384 w930344 : Set P → Prop} (s1 : F.w755641 Y (w357546 θ) w060384) (s2 : F.w755641 Y (w357546 θ) w930344)
    {s μ ω ω' : ℕ} {w203621 w609610} (h : w353565 Y θ w060384 w930344 j s w203621 w609610) (hV : F.w989219 Y (w357546 θ) V) {Z : Set (Fin j → P)}
    (hj : μ + s < j) (w621253 : w837530.w923175 (w043532 j Y) (w857491 θ) w203621 ω Z) (l : ω ≤ ω') (c0 : Fintype.card (Fin j → κ) + 2 ≤ ω') (w823839 : w043532 j V ⊆ Z)
    (w517678 : ∀ W ⊆ Z, F.w989219 (w043532 j Y) (w357546 (w857491 θ)) W → F.dim (w043532 j Y) (w357546 (w857491 θ)) W ≤ μ + j * F.dim Y (w357546 θ) V) :
    ∃ Q : MvPolynomial κ ℂ, (∃ k ≤ ω * ω' ^ w056784.A.w219224 (Fintype.card (Fin j → κ)), Q.IsHomogeneous k) ∧ (∃ p ∈ V, eval (θ p) Q ≠ 0) ∧
      ∀ W, F.w989219 Y (w357546 θ) W → W ⊆ V → F.w316019 Y (w357546 θ) w060384 W < F.w316019 Y (w357546 θ) w060384 V → ∀ p ∈ W, eval (θ p) Q = 0 := by
  classical
  obtain ⟨w802905, w538570, w179563⟩ := w621253
  obtain ⟨w942810, w524794⟩ := w898034 w097175 j
  have no := (fx.w602140 _ _ _ _ _ w524794).1
  have w544947 := (fx.w398042 _ _ _ (fx.w602140 _ _ _ _ _ w097175).1).2.2.2.1
  have mn' := (fx.w398042 _ _ _ no).2.2.2.1
  have w902116 : ∀ W, F.w989219 (w043532 j Y) (w357546 (w857491 θ)) W → ∃ p ∈ W, w203621 (w609610 p) ∧ W ⊆ w609610 p := fun W u =>
    let ⟨p, a, b⟩ := gen w524794 fx u h.w361913.1 fun S m => (h.sub S m).1
    have c := (h.w361913.2 p (w042137 u.1 a)).1
    ⟨p, a, c.1, b _ c.1 c.2⟩
  obtain ⟨U, hU⟩ := s2.2 V hV
  obtain ⟨T, hT⟩ := s1.2 U (s2.1 U hU.1.1)
  have w119351 := w537607 (j := j) w097175 fun _ => hV
  obtain ⟨p₀, g1, -, g2⟩ := w902116 _ w119351
  have lo := h.low V U p₀ hV hU (fun i => g1 i trivial) g2
  have ex : ∀ W ∈ w802905.toFinset.filter fun W => p₀ ∉ W, ∃ (Q : MvPolynomial (Fin j → κ) ℂ) (k : ℕ), k ≤ ω' ^ w056784.A.w219224 (Fintype.card (Fin j → κ)) ∧
      Q.IsHomogeneous k ∧ eval (w857491 θ p₀) Q ≠ 0 ∧ ∀ q ∈ W, eval (w857491 θ q) Q = 0 := fun W m => by
    obtain ⟨m1, w066881⟩ := Finset.mem_filter.1 m
    have w894543 := w802905.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := w056784.A.w145985 fx w524794 w894543.1 c0 (w056784.A.w992178.mono (w179563 W w894543) l)
    by_contra hc
    exact w066881 (c2.superset ⟨w042137 w119351.1 g1, fun Q hQ => by_contra fun z => let ⟨⟨k, a, b⟩, _⟩ := c1 Q hQ
      hc ⟨Q, k, a, b, z, fun T hT => (c2.subset hT).2 Q hQ⟩⟩)
  choose! Θ k w456038 w475049 w303567 w824431 using ex
  obtain ⟨Q, w087246, w105579, w358612⟩ := w694028 (IsHomogeneous.prod _ Θ k w475049) g1 (by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 w303567)
    (S := {y | ∃ W, (F.w989219 Y (w357546 θ) W ∧ W ⊆ V ∧ F.w316019 Y (w357546 θ) w060384 W < F.w316019 Y (w357546 θ) w060384 V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using fun i => hτ i trivial
    have w518100 := w537607 w097175 fun i => (hW i).1
    obtain ⟨p, h1, h2, h3⟩ := w902116 _ w518100
    obtain ⟨W', w187560, w247127, w850106⟩ := w920557 fx.w398042 no w203621 w518100 ((Set.pi_mono fun i _ => (hW i).2.1).trans w823839)
    have w487940 : W' ∈ w802905.toFinset.filter fun W => p₀ ∉ W := Finset.mem_filter.2 ⟨w802905.mem_toFinset.2 w247127, fun m => by
      choose S hS using fun i => s1.2 _ (hW i).1
      have w978905 := hU.1.2.trans hT.1.2
      obtain ⟨p', r1, r2⟩ := h.up U S p hU.1.1 (fun i => ⟨(hS i).1.1, hU.1.2 ((hW i).2.1 (h1 i trivial)), (hS i).1.2 (h1 i trivial)⟩)
        T hT fun i => (hS i).2 ⟨hT.1.1, (hW i).2.1.trans w978905⟩
      have w080042 := (h.w361913.2 p' fun i _ => (r1 i).1).1
      have e1 := mn' _ _ ((h.w361913.2 p (w042137 w518100.1 h1)).2 ⟨w080042.1, w324742 (h.sub _ w080042.1).1 (w042137 w518100.1 h1) w080042.2 fun i => (r1 i).2⟩)
      have e2 : ∑ i, ((F.dim Y (w357546 θ) (S i) : ℤ) + F.dim Y (w357546 θ) U - F.dim Y (w357546 θ) T) ≤
          ∑ i, ((F.dim Y (w357546 θ) (W i) : ℤ) + (F.dim Y (w357546 θ) U - F.dim Y (w357546 θ) V - 1)) := Finset.sum_le_sum fun i _ => by
        obtain ⟨S', a, b, c⟩ := (w199134 (Y := Y) (𝓕 := w357546 θ) (hS i).1.1 (hS i).1.2).2
        have := w544947 _ _ ((hS i).2 ⟨a, b⟩)
        have := (w199134 (Y := Y) (𝓕 := w357546 θ) hT.1.1 w978905).1
        have := (hW i).2.2
        omega
      rw [Finset.sum_add_distrib (f := fun i => (F.dim Y (w357546 θ) (W i) : ℤ)), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Nat.cast_sum, mul_sub, mul_sub, mul_one, ← Nat.cast_mul, ← Nat.cast_mul] at e2
      have w694113 := w422771 w097175 fx _ W (fun i => (hW i).1) le_rfl
      have w033666 := (w199134 (Y := w043532 j Y) (𝓕 := w357546 (w857491 θ)) h2 h3).1
      obtain ⟨q, -, a, b⟩ := w902116 _ w247127.1
      obtain ⟨S', a', b', w574061⟩ := (w199134 (Y := w043532 j Y) (𝓕 := w357546 (w857491 θ)) a b).2
      have w727708 := lo.trans (mn' _ _ ((h.w361913.2 p₀ (w042137 w119351.1 g1)).2 ⟨a', b' m⟩))
      have w586233 := w517678 W' w247127.2.1 w247127.1
      have w734877 := (Nat.cast_le.2 e1).trans (r2.trans (add_le_add le_rfl e2))
      omega⟩
    rw [map_prod]
    exact Finset.prod_eq_zero w487940 (w824431 W' w487940 _ (w187560 fun i _ => hτ i))
  refine ⟨Q, ⟨_, (Finset.sum_le_card_nsmul _ _ _ w456038).trans (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)), w087246⟩, w105579,
    fun W a b c y m => w358612 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ w802905] at w538570

theorem w868143 {k R : ℕ} (b : w299695.w524132 R) (l : k ≤ 999 := by norm_num) : E k R ≤ w399838.A 3 R :=
  have : 65536 ≤ R := b
  (w978724 (by omega) (by omega)).trans ((show ack 6 R = w399838.A 1 R by unfold w399838.A; rfl).le.trans (w599283 (by norm_num) R))

theorem w442403 (G : w228282.w486896) (fx : w409063) (w113447 : w697402) (p1 : w250134.w047994) (p2 : w250134.w260135) : w369628 := by
  intro P κ _ Y θ 𝒯 w060384 w930344 b c w097175 s1 s2 _ hb hn _ H d V hV hd
  have B : w299695.w524132 (d + b) := le_trans hb le_add_self
  have a1 : ∀ {k}, Le k (d + b) (Fintype.card κ) := Le.v570375 (hn.trans le_add_self)
  have a2 : ∀ {k}, Le k (d + b) (F.dim Y (w357546 θ) V) := Le.v570375 (((v072991 G w097175 hV hd).1.trans hn).trans le_add_self)
  have a3 : ∀ {k}, Le k (d + b) d := Le.v570375 le_self_add
  generalize ev : F.dim Y (w357546 θ) V = v at hd a2
  have w560602 : Le 3 (d + b) ((d + 1) ^ (v + 1)) := (a3.add Le.v952775).pow (a2.add Le.v952775)
  obtain ⟨μ, hμ⟩ : ∃ μ, Fintype.card κ * (d + 1) ^ (v + 1) = μ := ⟨_, rfl⟩
  have w531508 : Le 4 (d + b) μ := hμ ▸ a1.mul w560602
  obtain ⟨j, hj⟩ : ∃ j, μ + b + 1 = j := ⟨_, rfl⟩
  have w142267 : Le 6 (d + b) j := hj ▸ (w531508.add (Le.v570375 le_add_self)).add Le.v952775
  have a7 : Le 9 (d + b) (μ + j * v + 2) := Le.add (Le.add w531508.mono (w142267.mul a2)) Le.v952775
  have w955566 : Fintype.card (Fin j → κ) ≤ E 1 (d + b) := w938564 B (by simpa using (a1.pow w142267).mono (k := 99))
  choose Φ w085608 f1 f2 w207706 using w785747 (j := j) (w := μ + j * v) G fx w113447 p1 w097175 hV ev hd (B.E 1) (hμ ▸ le_rfl)
    (w938564 B (Le.add a7.mono (Le.mul w142267.mono a1))) (w938564 B w560602.mono) (w938564 B (Le.add Le.v952775 (Le.mul (Le.add a2 Le.v952775) a3)))
    (w938564 B (Le.add Le.v952775 w142267.mono))
  rw [show E 2 (E 1 (d + b)) = E 3 (d + b) from w299695.w579519 2 1 _] at f1
  obtain ⟨w203621, w609610, h, w621253⟩ := H (w399838.A 3 (d + b)) j ((w938564 B w142267.mono).trans (w868143 B))
  obtain ⟨w942810, w524794⟩ := w898034 w097175 j
  replace w621253 := w621253 (Set.range fun cc => rename (Sum.inr ∘ cc) (Φ cc)) (by
    rintro _ ⟨cc, rfl⟩
    refine ⟨fun t ρ r1 r2 => ?_, (f2 cc).imp fun k u => ?_⟩
    · rw [aeval_rename]
      refine (p2 _ _ _ (2 ^ E 3 (d + b)) (f1 cc).1 (fun m => by exact_mod_cast (f1 cc).2 m) _ ρ r1 fun i => r2 _).trans
        (mul_le_mul ?_ (pow_le_pow_right₀ r1 (w868143 B)) (by positivity) (by positivity))
      have : (E 3 (d + b) + 1) ^ (μ + j * v + 2) * 2 ^ E 3 (d + b) ≤ 2 ^ w399838.A 3 (d + b) := ((v791119 (k := 3) B (Le.mul (Le.pow
        (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.v570375 (w299695.up (w938564 B a7.mono)))) (Le.pow Le.v952775 (Le.v570375 le_rfl)))).trans
        (w868143 B)).trans Nat.lt_two_pow_self.le
      rw [Fintype.card_fin]
      exact_mod_cast this
    · rw [show (Sum.elim (fun _ => 0) fun _ => 1 : Fin 0 ⊕ (Fin j → κ) → ℕ) = 1 from funext (by rintro (i | i); exacts [i.elim0, rfl])]
      exact u.rename_isHomogeneous)
  beta_reduce
  generalize c (w399838.A 3 (d + b)) = ω at w621253 ⊢
  have l : d + b ≤ ω + d + b := by omega
  have B' := B.mono l
  have w595379 := w955566.trans (w299695.w689939 1 l)
  have a0 : ω ≤ E 1 (ω + d + b) := w299695.w718892 1 (by omega)
  have key := v537254 (μ := μ) fx w097175 s1 s2 h hV (by omega) w621253 (a0.trans le_self_add) (Nat.add_le_add_right w595379 2)
  rw [ev] at key
  obtain ⟨Q, ⟨k, q0, w087246⟩, w105579⟩ := key (fun p m => ⟨w042137 (w537607 w097175 fun _ => hV).1 m, by
      rintro _ ⟨cc, rfl⟩
      rw [aeval_rename]
      exact w207706 cc p m⟩) fun W u w => v815322 w524794 fx w fun cc =>
    ⟨map (Int.castRingHom ℂ) (Φ cc), fun z => w085608 cc (map_injective _ Int.cast_injective (z.trans (map_zero _).symm)),
      (f2 cc).imp fun _ a => a.map _, fun p m => (w182879 _ _).trans (by
        have := (u m).2 _ ⟨cc, rfl⟩
        rw [aeval_rename] at this
        exact this)⟩
  exact ⟨Q, ⟨⟨k, q0.trans ((v791119 (k := 1) B' (Le.mul (Le.v570375 a0) (Le.pow (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.mul (Le.pow Le.v952775
    (Le.mul (Le.add (Le.v570375 w595379) Le.v952775) (Le.add (Le.v570375 w595379) Le.v952775))) (Le.pow (Le.add (Le.v570375 w595379) Le.v952775) Le.v952775))))).trans
    (w868143 (k := 1 + 1) B' (by norm_num))), w087246⟩, fun _ => trivial⟩, w105579⟩
end w837530.w589179
