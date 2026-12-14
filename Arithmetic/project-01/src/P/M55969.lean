import P.M29228

namespace w595962.v531393

section
open w242173.K Matrix Module Height

theorem w072379 : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : w644027 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → w421579 W →
      w450381 n W → w725534 z.Ω W k → logHeight z.y ≤ w710886 n := by
  unfold w710886
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.w137852 k₀ hM z.w499241 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.w799957
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => w807244 hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [w010727 hW, e, q, Pi.zero_apply, mul_zero])
  have w568087 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := w706390 (δ := w529675 (Fin h) 2) (ε := w529675 (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • w071700 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero w568087) (w807244 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := w321539 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (w529675 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem w952398 : ∀ (g h k n : ℕ) (L : w807688.w870640) [NumberField L]
    (z : w644027 g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n → w421579 W →
    w450381 n W → w725534 z.Ω W k → w450381 (w090824 n) z.Ω := by
  have bound := w072379
  unfold w090824
  generalize w710886 = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.w344674 (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def w179268 (β n S : ℕ) : Prop := w024036 β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  w957564 Λ Ω ∧ w450381 S Ω ∧ w836993 (w382696 Ω) j ∧ w687449 j (-J _ ℤ) S

section
open Matrix NumberField Module w814108 w217432 w357067 w357067.w664428 w892023

theorem w952553 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w528229 M C) (level : ∀ g, w586307 g ∣ M g) {E : ℕ}
    (p : w863521 M C β ≤ E) : w179268 β n (w385343 β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [w863521, w385343] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : w032286 (w401342 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : w352827 D ≤ w352827 E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold w352827
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : w352827 E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * w807688.dim A ≤ 32 * β := by omega
  have g₄ : 8 * w807688.dim A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := w821443 β n K A σ U t u hb hA hK good x
  obtain ⟨j, w443008, pr⟩ := w974556 factor.1
  refine ⟨Ω, j, factor, ?_, w443008, ?_⟩
  · obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A)
    obtain ⟨L, _, z, rfl, deg, w739387⟩ := own _ (w401342 β + m) M₀ w376869
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg w739387
    have le : n ≤ w871670 β n := le_add_right le_add_self
    exact (z.w344674 M₀ w376869 (le_add_left (deg.trans hE)) (θ.w019347 z (hc _ g₁ _ deg)
      (w739387.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, w376869, θ⟩ := h (8 * w807688.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (w611892 (b := w401342 β + m) M₀ w376869 le_self_add
    (le_add_left (hm _ g₄)))
  refine (v343273 _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (w443008.v440608.w211260 (H := 3 ^ (E * (1 + Y) + E)) M₀ w376869 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, w502884⟩ => ?_)).mono le_self_add
  · rw [w015496, ← w166684]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, w739387⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [w502884, ← w370119, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg w739387
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    w741426 (θ.w019347 z (hc _ g₄ _ deg)
      (w739387.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem w179268.w350224 (s : w179268 β n S) (k : ℕ) :
    w024036 β n fun Λ => ∀ Ω, w041200 Λ Ω k.factorial → w450381 (w254969 β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro w283376 w952398
  unfold w254969
  generalize w591203 = F, w090824 = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨w976298, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, w443008, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor w443008 (span.mono (by omega))
    ⟨w976298, N, hN, ker, fun v w573381 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v w573381) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := w455671 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := w360514 (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.v482476 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.w384715 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open Matrix w807688
open private v431334.w923518 w957564.w923518 w705118.w027430 from P.M29564

theorem w179268.w413977 (s : w179268 β n S) {t : ℕ} (ht : S + 16 * β ≤ t) : w418149 β n fun F =>
    w071226 F.complex (w194263 t).factorial ∧
      ∃ E, w223412 F.complex E (w194263 t).factorial := by
  unfold w194263
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, w443008, span⟩ := s K A _ _ _ _ hb hd hK good F.w930496
  obtain ⟨j', w032781, pr⟩ := w974556 fac.1
  obtain rfl : j = j' := w443008.v193183 (w443008.1.trans w032781.1.symm)
  have card : Fintype.card (Fin (8 * w807688.dim A) ⊕ Fin (8 * w807688.dim A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : w687449 j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by omega)))) h.2⟩
  exact ⟨(w957564.w923518 fac F.w154870 F.kernel w443008 (v431334.w923518 pr card span)).v873494
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (w705118.w027430
      (fac.w306530 w443008 (Nat.factorial_ne_zero _) (v259879 _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.w154870 F.kernel).imp
      fun E h => h.v873494 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem w179268.w692453 (s : w179268 β n S) : w418149 β n fun F => ∀ χ, w063272 χ →
    ∃ P, w223412 F.complex P (w657636 β S).factorial ∧ ∀ s, w403993 (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.w413977 le_rfl K A e g F hb hg hK good
  unfold w657636
  generalize w194263 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact w126050 _ _ F.complex F.law χ E _ (by simp; omega) (hd.v873494 hdvd) (hE.v873494 hdvd)
    (w800117 K A e g F χ hχ E _ hE) fun s a ha => (w842965 K A A e g F F a ha).1 s

end

open w814108 w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Module w357067 w357067.w664428 NumberField Height

theorem w179268.w569673 (s : w179268 β n S) (t : ℕ) : w418149 β n fun {_ _ _ g} F =>
    ∀ k M (X : v748001 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.v372544 X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.v149832 M (w334599 β n S t) ω ∧ ∀ b, X.w773997 M (w334599 β n S t) (c • X.v414582 b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.v414582 b x) = c * X.v414582 b x := by
  obtain ⟨h, q⟩ := And.intro (s.w350224 t) w072379
  simp only [w334599]
  generalize w254969 β S t = H, w710886 = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ w427199 d c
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
  have low := h K A _ _ _ _ hb hg hK good F.w930496 X.Ω ⟨X.w499241, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := w455671 K n
  obtain ⟨e', ε, _, _, Y, ρ, w774495, eq', -, r⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := F.exp) rfl
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ X.w499241 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, w739387⟩ := w360514 (n := β + t) (le_add_right hb) (le_add_right hg) M₀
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

end w595962.v531393
