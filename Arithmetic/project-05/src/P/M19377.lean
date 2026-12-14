import P.M33326
import P.M95444
import P.M64476
import P.M44130
import P.M53557
import P.M98510

section

open w403962 w403962.w864268 w403962.v724242 w403962.v227629 w403962.w732699 w403962.w814108
namespace w595962.v531393

section
open Matrix Module Height

theorem w072379 : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : w644027 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → w021954 W →
      w450381 n W → w725534 z.Ω W k → logHeight z.y ≤ w710886 n := by
  unfold w710886
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.w137852 k₀ hM z.w499241 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.w799957
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => w807244 hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [w010727 hW, e, q, Pi.zero_apply, mul_zero])
  have w568087 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := w706390 (δ := v892385 (Fin h) 2) (ε := v892385 (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • w071700 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero w568087) (w807244 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := w321539 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (v892385 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

theorem w952398 : ∀ (g h k n : ℕ) (L : w158202) [NumberField L]
    (z : w644027 g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n →
      w021954 W →
    w450381 n W → w725534 z.Ω W k → w450381 (w629364 n) z.Ω := by
  have bound := w072379
  unfold w629364
  generalize w710886 = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.w344674 (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by
    omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add,
      hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def w179268 (β n S : ℕ) : Prop :=
  w024036 β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  w957564 Λ Ω ∧ w450381 S Ω ∧ w836993 (w382696 Ω) j ∧ w687449 j (-J _ ℤ) S

section
open Matrix NumberField Module

theorem w952553 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : w528229 M C) (level : ∀ g,
    w586307 g ∣ M g) {E : ℕ}
    (p : w863521 M C β ≤ E) : w179268 β n (w385343 β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [w863521, w385343] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : w814108.w032286 (w401342 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : w814108.w352827 D ≤ w814108.w352827 E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold w814108.w352827
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : w814108.w352827 E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * w752377 A ≤ 32 * β := by omega
  have g₄ : 8 * w752377 A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := w821443 β n K A σ U t u hb hA hK good x
  obtain ⟨j, w443008, pr⟩ := w974556 factor.1
  refine ⟨Ω, j, factor, ?_, w443008, ?_⟩
  · obtain ⟨M₀, w376869, θ⟩ := h (8 * w752377 A)
    obtain ⟨L, _, z, rfl, deg, w739387⟩ := own _ (w401342 β + m) M₀ w376869
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg w739387
    have le : n ≤ w871670 β n := le_add_right le_add_self
    exact (z.w344674 M₀ w376869 (le_add_left (deg.trans hE)) (θ.w019347 z (hc _ g₁ _ deg)
      (w739387.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, w376869, θ⟩ := h (8 * w752377 A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (w611892 (b := w401342 β + m) M₀ w376869 le_self_add
    (le_add_left (hm _ g₄)))
  refine (v343273 _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (w443008.v440608.w211260 (H := 3 ^ (E * (1 + Y) + E)) M₀ w376869 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, w502884⟩ => ?_)).mono le_self_add
  · rw [w015496, ← w166684]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, w739387⟩ :=
    p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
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
  generalize w591203 = F, w629364 = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨w976298, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, w443008, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor w443008 (span.mono (by omega))
    ⟨w976298, N, hN, ker, fun v w573381 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v w573381) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := w455671 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    w552837.w609087 (A := w552837.w209709 A) (g := w752377 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ w976298 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    w459748 (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by
      omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.w554820 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.w472529 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self))
      (eq.symm ▸ inside)

end

section
open Matrix

theorem w179268.w413977 (s : w179268 β n S) {t : ℕ} (ht : S + 16 * β ≤ t) :
    w418149 β n fun F =>
    w071226 F.complex (w194263 t).factorial ∧
      ∃ E, w223412 F.complex E (w194263 t).factorial := by
  unfold w194263
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, w443008, span⟩ := s K A _ _ _ _ hb hd hK good F.w930496
  obtain ⟨j', w032781, pr⟩ := w974556 fac.1
  obtain rfl : j = j' := w443008.v193183 (w443008.1.trans w032781.1.symm)
  have card : Fintype.card (Fin (8 * w752377 A) ⊕ Fin (8 * w752377 A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : w687449 j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by
      omega)))) h.2⟩
  exact ⟨(w957564.w923518 fac F.w154870 F.kernel w443008
    (v431334.w923518 pr card span)).v873494
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (w705118.w027430
      (fac.w306530 w443008 (Nat.factorial_ne_zero _) (v259879 _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.w154870 F.kernel).imp
      fun E h => h.v873494 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem w179268.w692453 (s : w179268 β n S) : w418149 β n fun F => ∀ χ, w063272 χ →
    ∃ P, w223412 F.complex P (w657636 β S).factorial ∧ ∀ s,
      w403993 (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.w413977 le_rfl K A e g F hb hg hK good
  unfold w657636
  generalize w194263 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact w126050 _ _ F.complex F.law χ E _ (by simp; omega) (hd.v873494 hdvd) (hE.v873494 hdvd)
    (w800117 K A e g F χ hχ E _ hE) fun s a ha => (w842965 K A A e g F F a ha).1 s

end

open Matrix Module NumberField Height

theorem w179268.w569673 (s : w179268 β n S) (t : ℕ) : w418149 β n fun {_ _ _ g} F =>
    ∀ k M (X : v748001 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.v372544 X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.v149832 M (w334599 β n S t) ω ∧ ∀ b,
        X.w773997 M (w334599 β n S t) (c • X.v414582 b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
          σ (c * X.v414582 b x) = c * X.v414582 b x := by
  obtain ⟨h, q⟩ := And.intro (s.w350224 t) w072379
  simp only [w334599]
  generalize w254969 β S t = H, w710886 = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ w427199 d c
  obtain ⟨L', _, w985445, w126281, fix⟩ := F.w945790 c (N := (16 * M) ^ 2) (D := D) (by
    positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans w427199
  have w376869 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have w032781 (m : v589840 (w752377 A) → ℤ) :
      w635763 X.Ω (w099752 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, w635763]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : v589840 (w752377 A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.w499241.w643088
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (w032781 (Sum.elim l.1 l.2))⟩
  have exp (m : v589840 (w752377 A) → ℤ) :
    k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← w032781, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.w930496 X.Ω ⟨X.w499241, N, hN, fun z o =>
    (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := w455671 K n
  obtain ⟨e', ε, _, _, Y, ρ, w774495, eq', -, r⟩ :=
    w552837.w609087 (A := w552837.w209709 A) (g := w752377 A)
    (u := F.exp) rfl
    ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩ X.w499241 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, w739387⟩ :=
    w459748 (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left w427199) w376869 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (w774495.w554820 X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => w774495.w472529 X.ne_zero r
  replace w739387 := w146794 hK size w739387
  replace eq := eq.trans eq'
  have w457948 := eq' ▸ Y.w457948
  generalize 3 ^ (w814108.w352827 D * _) = x₁, 3 ^ (w814108.w352827 _ * _) = x₂,
    w814108.w032286 _ = x₃ at b deg w739387 w126281
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.w499241 (eq ▸ low.mono (by
    omega)) (w480844 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := w589780 z.i hL (w739387.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ :=
    w589780 (B := B) (e.comp (algebraMap L' w456366)) (w985445.trans (by omega))
    (w126281.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := w348589 o₁ o₂
  obtain ⟨b₀, n₀⟩ :=
    Function.ne_iff.1 (w807244 X.w499241 (even_iff_two_dvd.2 (.trans (by decide) w376869)) M₀)
  have val := fun a x => X.w777464 M₀ d z eq b₀ a (x := x)
  refine ⟨(w071700 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀,
    ⟨(l₁.add ((w412408 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by
      omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩,
      fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.w199899 M₀ d w457948 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end w595962.v531393

end

section

open w403962.v724242
namespace w595962.v531393

open NumberField Module Height in
theorem w209785 : ∀ (n : ℕ) (K : w158202) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (w115993 K →* G), S.card ≤ w596692 n ∧ ∀ ρ : w115993 K →* G,
      (∃ Z : Finset w687479, ∀ s : w115993 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : w745039 K) (E : w758628 w) (s : w115993 K), n < E.p →
        w762857 E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold w596692
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := w881394 (w227343 ((w168538 n * w168538 n) ^ w168538 n *
    2 ^ w168538 n * w168538 n ^ w168538 n) (w168538 n + 1))
  rw [← w166684] at c
  let ι : w687479 →+* ℂ := (IsAlgClosed.lift : w687479 →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : w115993 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : w115993 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right
      (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := w816293 hK hG h u
  have mem (s : w115993 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ :=
      w474886 (ι.comp (s.1.toRingHom.comp (algebraMap L w687479))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : w115993 K,
    ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : w115993 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, w094868⟩ := q' s
  rw [z₂, w094868, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι
    (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem w179268.w574092 (s : w179268 β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (v589840 g) (v589840 g) ℝ × Matrix (v589840 g) (v589840 g) ℤ),
      (∀ g, (R g).card ≤ w254775 β S k) ∧ w418149 β n fun {_ _ _ g} F =>
        ∀ E, w223412 F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧
          v551114 F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.w350224 k) w072379
  obtain ⟨M, e, M₀, w376869, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * w586307 g = M g) ∧ (∀ g, M g ≠ 0) ∧
    (∀ g, 8 ∣ M g) ∧
      ∀ g, w586307 g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold w586307; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    w422190 (β + M g + k.factorial) + w254969 β S k + (g + g + 1 + M g) = Y g :=
      ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, w015496 g (M g) (3 ^ (w710886 (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g)
    ≤
      w254775 β S k := fun g o => by
    simp only [w254775, e, y]
    exact Finset.single_le_sum (f := fun g => w015496 g (M g) (3 ^ (w710886 (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize w254775 β S k = B, w254969 β S k = G, w710886 = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    w016619 (M₀ g) (w376869 g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => w982893 (R g ×ˢ Finset.univ)
    fun x y t => w834473.v633342 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, w443008, f⟩ := w756920 F.w154870 hE.alternating hE.positive
  obtain ⟨E', w745764⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, w745764]
  have cast (m : v589840 _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ w382696 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← w443008, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : w041200 F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩,
        ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, w083166 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((w382696 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.w930496 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ :=
    cover.w693740 k₀ (M₀ (w752377 A)) (w376869 _) hb hg good F.w930496
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (w741426 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero
      (M₀ _) deg z.w499241
      (small.mono (y _ ▸ le_add_right le_add_self)) (w480844 _)).trans
        (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (w682058 d (w443008 ▸ F.w154870) f i t u)

theorem w179268.v776834 (s : w179268 β n S) :
    ∀ g ≤ β, w574526 g (min β n) n (v487260 β n S) := by
  classical
  unfold v487260
  intro g hg K _ A hd hD hA good
  obtain ⟨w675720, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := w700985 K
  let e : w687479 →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := w687479) (M := ℂ)).toRingHom
  have F : ∀ i, w683817 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.w574092 (w657636 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ :=
    w209785 (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (v589840 g) (v589840 g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (v589840 g) (v589840 g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by
        omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.w692453 K (A i) e g (F i) w675720 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha w745081 w028350 using fun i => p K (A i) e g (F i) w675720 hg ⟨hd,
    hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, v513519 (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z w512847 s hs => w515153 (hb i) (w512847 s hs))
    fun w E s hp hs => w515153 (hb i) (w683817.w756377 (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3)
        ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, w713276, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, v513519 (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul
      (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, w654578⟩ := Prod.mk.inj heq
  have lin : v551114 (F i).complex (F i').complex (b i' * a i) :=
    v551114.mul (v551114.v308409 (w745081 i') (hb i')) (hxx ▸ w745081 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← w028350 i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, w028350 i]
  obtain ⟨conj, iso⟩ := w842965 K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', w952638, cf'⟩ := conj s
    rwa [w280816 (hE i) (Nat.factorial_ne_zero _) inv lin w952638 keep ((Group.isUnit s).map
      (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (w002014 (hb i) (hb i') w654578 s)] at cf'
  exact ⟨i, i', w713276, u, φ, hφ⟩

end w595962.v531393

end

section

open w403962.v724242
namespace w595962.v531393

open NumberField Module

theorem w179268.v885381 {β n S : ℕ} (s : w179268 β n S) : v992012 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : w687479 →+* ℂ := (IsAlgClosed.lift : w687479 →ₐ[ℚ] ℂ)
  have key (K : w158202) [NumberField K] (A : w440208 K) (hd : finrank ℚ K ≤ min β n)
    (w739387 : (discr K).natAbs ≤ n)
      (good : w205631 β n A) (F : w683817 A e (w752377 A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (w700985 K).1
    have ⟨_, hE, inv⟩ := s.w692453 K A e _ F d₁ good.1 ⟨d₃, w739387⟩ good.2 χ hχ
    show ∃ X, F.v372544 X ∧
      _ from (F.w575774 hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.w569673 (w660788 β (w657636 β S).factorial) K A e _ F d₁ good.1 ⟨d₃,
        w739387⟩ good.2 _
        (w660788 (w752377 A) (w657636 β S).factorial) X (by
          unfold w660788 w100696; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (w860312 (by
          positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.w692453, fun K _ A hd w739387 good => ?_, fun K _ A hn hd w739387 good => ?_, s.v776834⟩
  all_goals
    obtain ⟨F⟩ := ((w700985 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd w739387 good F
  · unfold w866604
    exact cover.w540575 w700985 w842965 good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ :=
      w336885 w700985 w842965 w719430 w348252 cover good.1 hn
      (le_min_iff.1 hd).2 ((w788670 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans w739387)) ⟨le_rfl,
          good.2⟩ c₀ h low rfl rfl
    simp only [w966917]
    exact ⟨m, C, p, q, u⟩

theorem w892730 (b S : ℕ) : 9 ∣ (w657636 b S).factorial := by
  unfold w657636 w249687 w157836
  generalize w194263 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem w124117 : w758393 := fun e _ h _ _ _ p =>
  (w952553 (w796635 h) (w429577 e) p).v885381

end w595962.v531393

end
