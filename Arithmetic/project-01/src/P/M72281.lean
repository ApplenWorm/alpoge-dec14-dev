import P.M11722

namespace w595962

variable {β : ℕ → ℕ}

section
open Matrix w807688
open private w071226.v873494 w223412.v873494 v431334.w923518 w957564.w923518
  w705118.w027430 from P.M29564

theorem w162011 (hβ : ∀ n, β n ≤ n) (s : w411605 β) : w714951 β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := v259879
  let t : ℕ → ℕ := fun n => S n + 16 * n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := w823596.w686899.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := w823596.w686899.v038148 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, w823596.w686899.add (w823596.w686899.mul (w823596.w686899.v038148 hs)
      (w823596.w686899.pow (w823596.w686899.add (w823596.w686899.mul hs hs) (.const 1)) hs)) (w823596.w686899.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, w443008, span⟩ := s n K A _ _ _ _ hb hd hK good F.w930496
  replace hd := hd.trans (hβ n)
  obtain ⟨j', w032781, pr⟩ := w974556 fac.1
  obtain rfl : j = j' := w443008.v193183 (w443008.1.trans w032781.1.symm)
  have card : Fintype.card (Fin (8 * w807688.dim A) ⊕ Fin (8 * w807688.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : w687449 j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨w071226.v873494 (w957564.w923518 fac F.w154870 F.kernel w443008 (v431334.w923518 pr card span))
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (w705118.w027430
      (fac.w306530 w443008 (Nat.factorial_ne_zero _) (f _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.w154870 F.kernel).imp
      fun E h => w223412.v873494 h (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem w779669 (hβ : ∀ n, β n ≤ n) (l : v314152) (c : w637974)
    (b : w714951 β) (i : v434344) : w116828 β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  replace hg := hg.trans (hβ n)
  have hdvd : (H n).factorial ∣ (H n + 2 * n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (w071226.v873494 hd hdvd) (w223412.v873494 hE hdvd)
    (c K A e g F χ hχ E _ hE) fun s a ha => (l K A A e g F F a ha).1 s

end

section
open Matrix NumberField Module w814108 w217432 w357067 w357067.w664428 w892023

theorem w555409 (hβ : ∀ n, β n ≤ n) (f : w207923) (q : w430110) (s : w411605 β) :
    w873559 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := w020505
  have hH : Computable fun x : ℕ × ℕ => Q (w422190 (x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * x.1 + (F (S x.1 + 16 * x.1 + x.2)).factorial)) := by
    generalize w422190 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (w422190 (n + 8 + k.factorial) + S n + (9 * n + (F (S n + 16 * n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨w976298, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, w443008, span⟩ := s n K A σ U t u hb hA hK good x
  replace hb := hb.trans (hβ n)
  replace hA := hA.trans (hβ n)
  have inside := f _ _ (S n + 16 * n + k) _ W j Ω (by omega) factor w443008 (span.mono (by omega))
    ⟨w976298, N, hN, ker, fun v w573381 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v w573381) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := w455671 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := w360514 (n := n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.v482476 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.w384715 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open w814108 w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 NumberField Height

attribute [local irreducible] Computable in
theorem w783149 (hβ : ∀ n, β n ≤ n) (h : w873559 β) : w894579 β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := w072379
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * n)).factorial * n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (w352827 D * (n * n.factorial + n + 1)) + (w032286 (n + t) + 3 ^
        (w352827 (w032286 (n + t)) * (n * n.factorial + n + 1))) + (H n t + (n + n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * x.1)).factorial * x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable w032286 := by
      unfold w032286
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (w352827 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := w571240
      generalize w352827 = τ at this ⊢
      fun_prop
    exact ⟨_, w686899.add (w686899.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (w686899.add .fst .snd)))))
      (w686899.add hH (by fun_prop : Computable fun x : ℕ × ℕ => x.1 + x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb' hg' hK good k M X M₀ w427199 d c => ?_⟩
  have hb := hb'.trans (hβ n)
  have hg := hg'.trans (hβ n)
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, w985445, w126281, fix⟩ := F.w945790 c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans w427199
  have w376869 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have w032781 (m : v589840 (w807688.dim A) → ℤ) :
      w443008 X.Ω (w502884 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, w242173.K.w443008]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : v589840 (w807688.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.w499241.w867373
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (w032781 (Sum.elim l.1 l.2))⟩
  have exp (m : v589840 (w807688.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← w032781, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb' hg' hK good F.w930496 X.Ω
   ⟨X.w499241, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := w455671 K n
  obtain ⟨e', ε, _, _, Y, ρ, w774495, eq', -, r⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := F.exp) rfl
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ X.w499241 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, w739387⟩ := w360514 (n := n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left w427199) w376869 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (w774495.v482476 X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => w774495.w384715 X.ne_zero r
  replace w739387 := w146794 hK size w739387
  replace eq := eq.trans eq'
  have w457948 := eq' ▸ Y.w457948
  generalize 3 ^ (w352827 D * _) = x₁, 3 ^ (w352827 _ * _) = x₂, w032286 _ = x₃ at b deg w739387 w126281
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.w499241 (eq ▸ low.mono (by omega)) (w480844 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := w589780 z.i hL (w739387.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := w589780 (B := B) (e.comp (algebraMap L' w340002)) (w985445.trans (by omega))
    (w126281.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := w348589 o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (w807244 X.w499241 (even_iff_two_dvd.2 (.trans (by decide) w376869)) M₀)
  have val := fun a x => X.w777464 M₀ d z eq b₀ a (x := x)
  refine ⟨(w071700 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((w412408 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.w199899 M₀ d w457948 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end

open w242173.K Module NumberField w807688

attribute [local irreducible] Computable in
theorem w411605.w336885 (hβ : ∀ n, β n ≤ n) (s : w411605 β) : ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : w870640) [NumberField K] n N (A : w589644 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      w205631 (β N) n A → ∃ k m, ∃ c : w838412 (dim A) k m, c.v225906 K n ∧ c.v721114 (H (n, N)) ∧ c.w012522 A := by
  obtain ⟨k, hk, covers⟩ := w741503 w700985 (w779669 hβ w842965 w800117
    (w162011 hβ s) (w814164 w447356))
  obtain ⟨B, hB, w569673⟩ := w783149 hβ (w555409 hβ w283376 w952398 s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, w100696 N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold w100696; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, w660788 N (k N).factorial = l N :=
    ⟨_, by simp only [w660788, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, w764789 (b N) (b N) = t N :=
    ⟨_, by unfold w764789; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, w419404 x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * w660788 x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [w419404, e₁, e₂, e₄]
    unfold w764789
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd w739387 ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (w739387.trans le)
  have w603302 := fun w E (o : N < v200799.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((w700985 K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK w603302
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := w569673 N (w660788 N (k N).factorial) K A e _ F d₁ d₂ hK w603302 _
    (w660788 (dim A) (k N).factorial) X (by unfold w660788 w100696; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := w595962.w336885 w700985 w842965 w719430 w348252 cover
    (d₂.trans (hβ N)) hn d₃ ((w788670 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans w739387)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, p, q, u⟩

end w595962
