import P.M92156

set_option autoImplicit false
noncomputable section
namespace w581521.w243304.w256058
open Matrix MvPowerSeries w581521.w397618 w581521.v169275
open w581521.w397618.w534253 hiding X ext
open w933418 (v921748 w940399 Eqv w014786 w524132 w277309 v083616 v159054 w015331 w605271 w151962 w488775 w265173 v527894 v025341)
variable {D : w063846} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {p j j' : ℕ} {A Δ : Subgroup T.G} {x : T.X} {v : v921748 p} {y : w295602 D.n ℝ}
  {f f' : T.R}

theorem w492209 {h h' : MvPolynomial (Fin (C.r 3)) v.V} (d : h'.IsHomogeneous j) (a : w265173 v C h y) (b : w265173 v C h' y) : w265173 v C (h * h') y := by
  obtain ⟨i, a, u⟩ := a
  obtain ⟨i', b, u'⟩ := b
  have s : ∀ (ξ : _ → ℂ) (c : ℂ), MvPolynomial.aeval (fun i => ξ i * c) h' = MvPolynomial.aeval ξ h' * c ^ j := fun ξ c => by
    simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s k => ?_
    rw [← d (MvPolynomial.mem_support_iff.1 k)]
    simp [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, mul_assoc]
  have e : v.V.valuation (C.θ 3 y i' / C.θ 3 y i) = 1 := ((v.V.valuation_le_one_iff _).2 (a.2.2.1 i')).antisymm
    ((inv_le_one₀ (v.V.valuation.pos_iff.2 (div_ne_zero b.2.1 a.2.1))).1 (by
      rw [← map_inv₀, inv_div]; exact (v.V.valuation_le_one_iff _).2 (b.2.2.1 i)))
  refine ⟨i, a, ?_⟩
  rw [map_mul, map_mul, u, one_mul, funext fun j => (div_mul_div_cancel₀ (a := C.θ 3 y j) (c := C.θ 3 y i) b.2.1).symm, s, map_mul, u', map_pow, e,
    one_pow, one_mul]
theorem w955998 (w059037 : ∀ x, w605271 v C (o.pr x) ↔ ∃ t : ℂˣ, m.w300491 v.V (t • x)) (K : w646443 m v.V Δ) (w322294 : m.w300491 v.V x) (w949345 : m.v542217 w340002 x) {O}
    (h : w956790 v o m A O) (a : y ∈ O) (i : w605271 v C y) : ∃ z j, ∃ f ∈ m.B v.V A, m.w300491 v.V z ∧ o.pr z = y ∧ T.v593690 j f ∧ v.V.valuation (T.ev z f) = 1 ∧
      ∀ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 → v159054 (o.mat η) (o.pr x) ∈ O := by
  obtain ⟨z, rfl⟩ := o.im.1.ge i.choose_spec.1
  obtain ⟨t, P⟩ := (w059037 z).1 i
  obtain ⟨j, f, b, d, u, k⟩ := h _ P ((w782745 t z).symm ▸ a)
  exact ⟨_, j, f, b, P, w782745 t z, d, u, fun η e w => o.eqv η x ▸ k _ (((K η e).1.2 x).2 w322294)
    (fun i => by rw [← inv_inv η, ← w001073]; exact v343061 w949345 _) w⟩
theorem w684590 (K : w646443 m v.V Δ) (w322294 : m.w300491 v.V x) (b : f ∈ m.B v.V A) (b' : f' ∈ m.B v.V A) (d : T.v593690 j f) (d' : T.v593690 j' f')
    (h : ¬ w929671 v.V Δ x (f * f')) : ∃ η ∈ Δ, v.V.valuation (T.ev (η • x) f) = 1 ∧ v.V.valuation (T.ev (η • x) f') = 1 := by
  by_contra! k
  refine h fun η e t u => ?_
  have P := ((K η e).1.2 x).2 w322294
  have l := (v.V.valuation_le_one_iff _).2 (w263381 P b)
  have l' := (v.V.valuation_le_one_iff _).2 (w263381 P b')
  rw [w546204 (w288762 d d') u, map_mul, map_mul]
  exact l.eq_or_lt.elim (fun a => mul_lt_one_of_nonneg_of_lt_one_right l zero_le (l'.lt_of_ne (k η e a)))
    fun a => mul_lt_one_of_nonneg_of_lt_one_left zero_le a l'

theorem w283685 (lv : F.w249175) : w734377 := by
  intro w845117 w124419 w663136 w619267 w729256 w159904 w072722 w176918 w460962 w613167 w697842 w895915 S al D c 𝔱 w774495 n n0
  have M0 : 0 < 3 * n := by omega
  have w654583 := dvd_mul_right 3 n
  obtain ⟨T, o, m, is⟩ := w719260 w845117 (S.C D) M0 w654583
  obtain ⟨x, rfl, w949345⟩ := (w159904 _ _ _ _ o m M0 w654583 is).1 _ (w072722 D c 𝔱 w774495).1
  obtain ⟨I, -⟩ := m.w729444 x
  have := (w072722 D _ 𝔱 w774495).2.1.to_subtype
  refine w157990 (w531484 (w613167 S al D _ 𝔱 _ T o m w774495 M0 w654583 is) (w697842 S al D _ 𝔱 _ T o m w774495 M0 w654583 is)) fun r _ hr ⟨w384715, den⟩ => ?_
  choose W _ _ _ w384715 using fun U : {U | w014786 (o.pr x) 𝔱 U} => w384715 U U.2 x rfl w949345 I
  refine w157990 (w531484 (w531484 (w748473 w384715) (w531484 den (w558869 w460962 al M0 w654583 is hr))) (w531484 (w531484 (w809396 (w159904 _ _ _ _ o m M0 w654583 is).2)
    (w809396 (w176918 _ _ _ _ o m M0 w654583 is).2.1)) (w531484 (w895915 S al D _ 𝔱 _ T o m w774495 M0 w654583 is) (w378871 ((w124419 T m m).2 x w949345)))))
    fun p v hp ⟨⟨w384715, den, K⟩, ⟨⟨G, w059037, op, _, op'⟩, w553964⟩, w368920, w322294⟩ => ?_
  obtain ⟨Δ, -, g, -⟩ := (w176918 _ _ _ _ o m M0 w654583 is).1 r (3 * n) ⊤
  have K₀ := K Δ fun η k => ((g η).1 k).1
  replace den := den Δ x g rfl w322294
  have top : ∀ η ∈ Δ, w570568 r (3 * n) ⊤ (o.mat η) := fun η k => ⟨(g η).1 k, fun _ _ => trivial, fun a h => by
    rw [show a = 0 from L.w128633 D.mem (ext_iff_mulVec.2 fun z => by rw [L.w605519, L.w860166.1 h z trivial, neg_zero, zero_mulVec]), mulVec_zero]⟩
  have out : ∀ {U} {Q : w427199 D.n ℚ → Prop}, (∃ α, w570568 r (3 * n) U α ∧ Q α) → ∃ j α, w940399 D D (r ^ j) α ∧ Eqv r (3 * n) α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
      (∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a) ∧ Q α := fun ⟨α, ⟨⟨⟨j, a⟩, b⟩, c, d⟩, e⟩ =>
    ⟨j, α, a, b, c, fun z h => d z (L.w860166.2 fun x k => by rw [L.w605519, h x k, neg_zero]), e⟩
  have two : ∀ U, w014786 (o.pr x) 𝔱 U → ∀ A, v080436 m A → m.w862183 v.V A → ∀ O O', w956790 v o m A O → w956790 v o m A O' → (∃ y ∈ D.v460018 U (o.pr x), y ∈ O) →
      (∃ y ∈ D.v460018 U (o.pr x), y ∈ O') → ∃ α, w570568 r (3 * n) U α ∧ v159054 α (o.pr x) ∈ O ∧ v159054 α (o.pr x) ∈ O' := by
    rintro U rk A l e O O' h h' ⟨y, w, a⟩ ⟨y', w', a'⟩
    obtain ⟨-, Δ, -, g⟩ := (w176918 _ _ _ _ o m M0 w654583 is).1 r (3 * n) U
    have K := K Δ fun η k => ((g η).1 k).1.1
    obtain ⟨z, j, f, b, P, rfl, d, u, k⟩ := w955998 w059037 K w322294 w949345 h a ((w384715 ⟨U, rk⟩).1 _ w)
    obtain ⟨z', j', f', b', P', rfl, d', u', k'⟩ := w955998 w059037 K w322294 w949345 h' a' ((w384715 ⟨U, rk⟩).1 _ w')
    obtain ⟨η, s, t, t'⟩ := w684590 K w322294 b b' d d' fun t => by
      have i := (w663136 T m _ p G A l.1 l.2.1 e).1
      obtain ⟨_, rfl | rfl, q, -⟩ := (w384715 ⟨U, rk⟩).2 Δ j j' g f (w046100 bot_le b) f' (w046100 bot_le b') d d' (fun y I τ c => ⟨i y I τ c f b, i y I τ c f' b'⟩) t
      exacts [u.not_lt (q z P w), u'.not_lt (q z' P' w')]
    exact ⟨_, (g η).1 s, k η s t, k' η s t'⟩
  refine ⟨⟨fun k h h' d d' ⟨y, _, a⟩ ⟨y', _, a'⟩ => out ?_, fun U rk => ⟨fun k h h' d d' a a' => out ?_, (w384715 ⟨U, rk⟩).1⟩⟩,
    fun M cp U u i f f' b b' e a a' => out ?_⟩
  · obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := w955998 w059037 K₀ w322294 w949345 (op k h d) a (a.imp fun _ => And.left)
    obtain ⟨z', j', f', b', P', rfl, c', u', k'⟩ := w955998 w059037 K₀ w322294 w949345 (op _ h' d') a' (a'.imp fun _ => And.left)
    obtain ⟨η, s, t, t'⟩ := w684590 K₀ w322294 b b' c c' fun t => by
      have n : ∀ f (b : f ∈ m.B v.V m.Γ) z, m.w300491 v.V z → ⟨f, (w619267 T m _ p G).1.le b⟩ ∈ m.v657442 v.V ⊤ → v.V.valuation (T.ev z f) < 1 := fun f b z P s =>
        (w729256 T m _ p G).1 f (w046100 bot_le b) (fun w W => (W _).2.2 s) z P
      obtain ⟨_, _, _, _, w113447⟩ := G.2
      exact (w113447.w844389.mem_or_mem (den (⟨f, _⟩ * ⟨f', _⟩) t)).elim (fun s => u.not_lt (n f b z P s)) fun s => u'.not_lt (n f' b' z' P' s)
    exact ⟨_, top η s, w492209 d' (k η s t) (k' η s t')⟩
  · obtain ⟨A, i, l, -⟩ := w553964 1 0 (Nat.coprime_one_left p)
    have w : ∀ O, w956790 v o m m.Γ O → w956790 v o m A O := fun O h x P a => (h x P a).imp fun _ => .imp fun _ => .imp_left (w046100 l.2.1)
    exact (two U rk A l (w368920 1 0 A (Nat.coprime_one_left p) i) _ _ (w _ (op k h d)) (w _ (op k h' d')) a a').imp fun _ t => ⟨t.1, w492209 d' t.2.1 t.2.2⟩
  obtain ⟨A, s, l, -⟩ := w553964 M 0 cp
  have E := w368920 M 0 A cp s
  have op := (op' M 0 A cp s E).2.2 i
  obtain rfl | rk := u
  · obtain rfl := e rfl
    obtain ⟨y, -, a⟩ := a
    obtain ⟨z, j, f, b, P, rfl, c, u, k⟩ := w955998 w059037 K₀ w322294 w949345 (op _ b) a ⟨i, a.1⟩
    obtain ⟨η, s, t, -⟩ := w684590 K₀ w322294 b b c c fun t => by
      have b := w046100 bot_le (mul_mem b b)
      have := (w729256 T m _ p G).1 _ b (((w729256 T m _ p G).2 Δ x K₀ (w159508 lv is g) w322294 den).1 _ b t) z P
      simp [u] at this
    exact ⟨_, top η s, (k η s t).1, by rw [map_mul, (k η s t).2, one_mul]⟩
  · exact (two U rk A l E _ _ (op f b) (op f' b') a a').imp fun _ t => ⟨t.1, t.2.1.1, by rw [map_mul, t.2.1.2, t.2.2.2, one_mul]⟩

end w581521.w243304.w256058
