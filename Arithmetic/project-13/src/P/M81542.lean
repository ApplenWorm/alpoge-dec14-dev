import P.M00775
import P.M59446
import P.M44118
import P.M29515

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893 w357961.w560388.w846893.w711854

private abbrev w387001 (K : Type) [Field K] {r n : ℕ} (S : Set (v973332 (w158898 r n))) :
    Subalgebra K (v129527 (v129527 K (w158898 r n)) (w158898 r n)) :=
  (MvPolynomial.mapAlgHom (σ := v973332 (w158898 r n)) (supported K S).val).range

private theorem w265059 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (v973332 (w158898 r n))}
    (hS : v696127 S) {u : v973332 (w158898 r n)} (hu : u ∈ S) :
    w073250 p (w158898 r n) K (X u) ∈ w387001 K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ w387001 K S := fun t ht =>
    ⟨C ⟨X t, w146260 ht⟩, by simp⟩
  have hX : ∀ t, (X t : v129527 (v129527 K (w158898 r n)) (w158898 r n)) ∈ w387001 K S :=
      fun t => ⟨X t, by simp⟩
  have hc : v978183 p K u ∈ w387001 K S :=
    w419313 u (w387001 K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : w073250 p (w158898 r n) K (X u) = v978183 p K u + C (X u) + X u := by rw [v978183]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem w150834 : w794885 := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (w387001 K S).comap (w073250 p (w158898 r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact w265059 p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = w073250 p (w158898 r n) K F := hG
  change ((w073250 p (w158898 r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem v140219 {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have w713276 : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [w713276]
  | add G H hG hH => simp [hG, hH]

private theorem w509001 {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem w186963 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : v174850 dep) :
    weight (fun v : v973332 dep => p ^ v.1.2) a = ∑ l, w731930 p a l := by
  simp only [w731930, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem w826270 (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : v174850 dep}
    (h : w731930 p b = w731930 p a + w731930 p c) :
    weight (fun v : v973332 dep => p ^ v.1.2) b =
      weight (fun v : v973332 dep => p ^ v.1.2) a + weight (fun v : v973332 dep => p ^ v.1.2) c := by
  rw [w186963, w186963, w186963, h, ← Finset.sum_add_distrib]
  rfl

private theorem w653050 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : v174850 dep}
    {u : v973332 dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ w731930 p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : v973332 dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [w731930] using h

private theorem w122871 (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : v973332 dep) (l : ι) :
    w731930 p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [w731930, weight_single]

private theorem w734369 {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : v174850 dep} {v : v973332 dep} (ha : a ∈ (D p K I (X v)).support) :
    w731930 p (Finsupp.single v 1) = w731930 p a + w731930 p I := by
  obtain ⟨b, hb, e⟩ := w166669 ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def w218811 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (v973332 dep)) :
    v129527 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (v129527 K dep) :=
  ((killCompl (R := v129527 K dep) Subtype.val_injective).restrictScalars K).comp (w073250 p dep K)

private theorem w781040 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (v973332 dep)) (Q : v129527 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (w218811 p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  v140219 _ _ _

theorem w417270 : w479054 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨w218811 p K S, ⟨fun v w573381 => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      w781040 S⟩
  · have w651042 : v ∈ S := by
      by_contra h
      exact w573381 ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [w781040, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, w379477]
      rfl
    · by_contra w713276
      obtain ⟨a, ha⟩ := ne_zero_iff.1 w713276
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (w734369 (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := w653050 p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [w122871, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v w651042 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, w781040] at hβ
    rw [← w509001]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (w794605 (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (v129527 K (w158898 r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := w826270 p (w734369 (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, w797683, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : v973332 (w158898 r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [w781040] at ha
    obtain ⟨b, hb, e⟩ := w166669 ha
    rw [← w509001, ← w826270 p e]
    exact hQ b hb

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w321660 {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem w916272 {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : v973332 (w158898 r n)} (w573381 : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * w269440 p v ≤ w269440 p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [w269440, w158898, w573381, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem w789707 {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : v973332 (w158898 r n)} {a : v174850 (w158898 r n)}
    (ha : a y ≠ 0) : w269440 p y ≤ v957260 p 1 a := by
  have h := w763942 (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, w846084.w221478] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := w846084.w166256 (p := p) (a.erase y)
  have h3 := w267481 (p := p) y
  nlinarith

theorem w101763 : w196897 := by
  intro w107538 dvd two ext pow w986246 w856761 w183657 p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ w646079 he hp w562577
  classical
  by_contra hnot
  let M : Submonoid (v129527 K (w158898 r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (w652669 p (c + 2 * δ) Q : Set (v129527 K (w158898 r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx w755455 => hnot ⟨x, hx, w755455.2, w755455.1⟩
  obtain ⟨q, hq, w941490, w780477⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 w780477 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, w221876, hRS, w450905, w914978⟩ := pow p K r m S Q c γ δ e hS hQ hδ w646079 he w562577
  have w248979 : w379328 p q (ρ * δ) R := by
    refine w986246 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ w450905
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact w941490
  have w551013 : R ∈ w271546 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have w415429 : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have w030575 : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast w415429
    exact w606670.2 fun a ha => (w606670.1 w914978 a ha).trans w030575
  obtain ⟨F, w857105, w736285, w080521⟩ := w856761 p K r (m + 1) q R (ρ * δ) hq w221876 w551013 w248979
  have hF0 : F ≠ 0 := w857105.ne_zero
  have w875129 : F ∈ supported K S := dvd _ K S F R w221876 hRS w736285
  have w713276 : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2
      (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have w205586 : F ∈ q := by
    obtain ⟨a, ha⟩ := w713276
    have h := w080521 a ha 0 (by
      rw [w846084.w097386]
      exact div_nonneg (w846084.w166256 a) hp0.le)
    rwa [w379477, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F w205586 (w321660 w875129 h))
  obtain ⟨v, w961853, w736210⟩ := w183657 p K r (m + 1) F w857105
  set G := D p K (Finsupp.single v 1) F with hG
  have w672845 : v957260 p 1 (Finsupp.single v 1) = w269440 p v := by
    rw [w846084.w221478, Nat.cast_one, one_mul]
  have w305340 : G ∈ q := by
    refine w080521 a ha _ ?_
    rw [w672845, le_div_iff₀ hp0, mul_comm]
    exact (w916272 w961853 hy).trans (w789707 hay)
  have w707638 : G ∈ supported K S := w107538 p K r (m + 1) S hS _ F w875129
  have w927910 : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' w713276 (v957260 p 1)
    have w444788 : F ∈ w271546 p _ K 1 (F.support.sup' w713276 (v957260 p 1)) :=
      w606670.2 fun b hb => Finset.le_sup' (v957260 p 1) hb
    have w912953 := w780248 (Finsupp.single v 1) w444788
    have w152520 : H ≠ 0 := by
      rintro rfl
      exact w736210 (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 w152520)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * w269440 p u) F H a₁ ha₁ b hb).2
    change v957260 p 1 a₁ + v957260 p 1 b ≤ v957260 p 1 d at hle
    rw [← hH] at hd
    have w484462 := w606670.1 w912953 d hd
    rw [w672845, ht] at w484462
    have := w846084.w166256 (p := p) b
    have := w267481 (p := p) v
    linarith
  obtain ⟨H, w863813, w152520, w158879⟩ := two _ K S y F G w857105 w875129 w707638 w927910
  have w285364 : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨w205586, w305340⟩)) w863813
  exact w152520 (hout H w285364 w158879)

end w439130.w846084

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private def w734060 (r m : ℕ) :
    ({v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}ᶜ : Set (v973332 (w158898 r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [w158898] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [w158898]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, w573381⟩ := v
    have h₂ : j ≠ 0 := w573381
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem w053356 (r m : ℕ) :
    ({v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}ᶜ : Set (v973332 (w158898 r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (w734060 r m), Nat.card_prod, Nat.card_fin,
      Nat.card_fin]

private theorem w430109 (r m : ℕ) : v696127 {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0} := by
  intro v w573381 u _ hu
  simp only [Set.mem_ofPred_eq] at w573381 ⊢
  omega

private theorem w961190 {r m : ℕ} {S : Set (v973332 (w158898 r (m + 1)))} (hS : v696127 S)
    {y : v973332 (w158898 r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) :
        v696127 (S \ {y}) := by
  intro v w573381 u hu₁ hu₂
  refine ⟨hS v w573381.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨w573381.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact w573381.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem w399198 (w551031 : w491570) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : v129527 K (w158898 r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ w271546 p _ K 1 γ)
        (hδ : 0 < δ)
    (w646079 : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (v973332 (w158898 r (m + 1)))) (c : ℝ), v696127 S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → w472901 (w652669 p c Q) S →
      w472901 (w652669 p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ w982016
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using w982016
  | succ n ih =>
    intro S c hS hsub hn hc w982016
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have w713276 : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2)
        (hfin.toFinset_nonempty.mpr w713276)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have w098429 : ∀ v ∈ S \ {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v w573381 =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr w573381)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega))
          (Nat.pow_le_pow_right he0 (by omega))) hp
    have w424931 := w551031 p K r m S y Q c γ δ e hS hy0 hγ hδ w646079 he hpk w982016
    have w560680 := Set.ncard_add_ncard_compl S
    have w438102 := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have w871604 : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (w961190 hS hy0 w098429)
      (fun v w573381 => ⟨hsub w573381, by rintro rfl; exact hy0 w573381⟩) hn' (by omega) w424931
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem w820782 : w138035 := by
  intro w462571 w551031 p _ K _ _ _ r m Q γ δ e hQ hγ hδ w646079 he hp
  have hstart : w472901 (w652669 p 0 Q) (Set.univ : Set (v973332 (w158898 r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [v957260], by rw [w379477]; rfl⟩,
        hQ, by simp [MvPolynomial.supported_univ]⟩
  have w982016 := w399198 w551031 p K r m Q γ δ e hγ hδ w646079 he hp (r * m) Set.univ 0
      (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, w053356]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, w795580⟩ :=
    w462571 p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e
        (w430109 r m) hγ hδ w646079 he w982016
  rw [w053356] at w795580
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, w795580⟩

end w439130.w846084

end

end
