import P.M35156
import P.M01991
import P.M42888
import P.M00885

set_option autoImplicit false
noncomputable section
namespace w175273.R.w715144
open Matrix Filter Topology w581521 w581521.H w581521.Z w581521.Z.v080436 w581521.Z.w117227 IntermediateField NumberField
open w810138.F (w340002 v343061)
open w228282.w642562 (w958879 w909225 ht w022064 w654877 w930260 w337852 w521768 w773707)
open Module (finrank)

section
variable {k : w870640} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ}
theorem w473141 (k : w870640) [NumberField k] : (1 : ℝ) ≤ finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
theorem w839249 (h : w654877 k P t) : 0 ≤ t :=
  nonneg_of_mul_nonneg_left (Finset.sum_empty.ge.trans (h ∅ (by simp))) (one_pos.trans_le (w473141 k))
theorem w322135 (wt : w930260) (h : w654877 k P t) (e : ∀ O (p : ℕ), p.Prime → O.valuation (p : ℂ) < 1 → Q O → P O) : w654877 k Q t := by
  simpa using (wt k).1 Unit Finset.univ (fun _ => P) (fun _ => t) Q (fun _ _ => h)
    fun O ⟨p, a, b⟩ q => ⟨(), Finset.mem_univ _, e O p a b q⟩
theorem w359202 (wt : w930260) (h : w654877 k P s) (h' : w654877 k Q t) : w654877 k (fun O => P O ∨ Q O) (s + t) := by
  simpa using (wt k).1 Bool Finset.univ (fun b => cond b P Q) (fun b => cond b s t) (fun O => P O ∨ Q O)
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => q.elim (fun a => ⟨true, Finset.mem_univ _, a⟩) fun a => ⟨false, Finset.mem_univ _, a⟩
end

theorem v791119 (w685942 : w970778) (wt : w930260) (f1 : w230523.w459039) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : w870640) [NumberField K] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
    (S : Finset (κ → ℂ)) (n : ℕ) (Q : ValuationSubring ℂ → Prop) (l : ℝ), S.card ≤ n →
    (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → (fun i => σ (ξ i)) ∈ S) → w654877 K Q l →
    (∀ (O : ValuationSubring ℂ) (p : ℕ) (σ τ : ℂ ≃+* ℂ), p.Prime → O.valuation (p : ℂ) < 1 → w521768 O σ → (∀ i, IsAlgebraic ℚ (ξ i)) →
      (∀ a ∈ K, τ a = a) → (∀ i, τ (ξ i) = σ (ξ i)) → (¬ ∀ i, τ (ξ i) = ξ i) → Q O) →
    ∃ (k : w870640) (_ : NumberField k), K ≤ k ∧ (∀ i, ξ i ∈ k) ∧ (finrank ℚ k : ℝ) ≤ finrank ℚ K * n ∧
      w909225 k ≤ w909225 K + c * (finrank ℚ k : ℝ) ^ 2 + n * l := by
  obtain ⟨c, hc⟩ := w685942
  refine ⟨|c|, abs_nonneg c, fun K _ κ _ ξ S n Q l hn hS hQ h => ?_⟩
  classical
  obtain ⟨K', _, K0, K1, K2⟩ := f1 K κ ξ S hS
  have le : K ⊔ adjoin ℚ (Set.range ξ) ≤ K' := sup_le K0 (adjoin_le_iff.2 (Set.range_subset_iff.2 K2))
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  haveI w086941 : NumberField ↥(K ⊔ adjoin ℚ (Set.range ξ)) := {}
  have key := hc K _ κ ξ (S.filter (· ∈ w773707 K ξ \ {ξ})) (fun _ => l) rfl
    (Set.ext fun v => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨And.right, fun a => ⟨by obtain ⟨⟨σ, s, rfl⟩, -⟩ := a; exact hS σ s, a⟩⟩)
    fun v m k' _ le' _ => w322135 wt (((wt K).2.2.2 k' Q l 0 (le_sup_left.trans le')).1 hQ) fun O p a b ⟨σ, i, e⟩ => by
      obtain ⟨⟨τ, s, rfl⟩, ne⟩ := (Finset.mem_filter.1 m).2
      exact h O p σ τ a b i (fun j => isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, K2 j⟩ : K'))) s (congrFun e)
        fun z => ne (funext z)
  refine ⟨_, w086941, le_sup_left, fun i => le_sup_right (a := K) (subset_adjoin _ _ ⟨i, rfl⟩), ?_, key.trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))) ?_)⟩
  · exact_mod_cast (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
      (K1.trans (Nat.mul_le_mul_left _ hn))
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans hn)) (w839249 hQ)

theorem v957874 {c e w f n L L₁ L₂ t d d₁ d₂ : ℝ} (c0 : 0 ≤ c) (e0 : 0 ≤ e) (w579066 : 0 ≤ w) (w085608 : 0 ≤ f) (n0 : 0 ≤ n) (w763331 : 0 ≤ L) (t0 : 0 ≤ t)
    (d0 : 1 ≤ d) (a0 : 0 ≤ d₁) (w277002 : 0 ≤ d₂) (a : d₁ ≤ d * e) (b : d₂ ≤ d₁ * f) (h₁ : L₁ ≤ L + c * d₁ ^ 2 + e * w)
    (h₂ : L₂ ≤ L₁ + c * d₂ ^ 2 + f * (t + n)) :
    L₂ + d₂ ≤ (1 + c * e ^ 2 + e * w + c * (e * f) ^ 2 + f + f * n + e * f) * (L + t + d ^ 2) := by
  have b' : d₂ ≤ d * (e * f) := b.trans ((mul_le_mul_of_nonneg_right a w085608).trans (mul_assoc _ _ _).le)
  have w396367 : d ≤ d ^ 2 := le_self_pow₀ d0 two_ne_zero
  obtain ⟨R, hR⟩ : ∃ R, R = L + t + d ^ 2 := ⟨_, rfl⟩
  have r2 : d ^ 2 ≤ R := by linarith
  have sq : ∀ {x u : ℝ}, 0 ≤ x → x ≤ d * u → c * x ^ 2 ≤ c * (R * u ^ 2) := fun x0 h => mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ x0 h 2).trans ((mul_pow _ _ _).trans_le (mul_le_mul_of_nonneg_right r2 (sq_nonneg _)))) c0
  have s1 := sq a0 a
  have s2 := sq w277002 b'
  have w624511 := le_mul_of_one_le_right (mul_nonneg e0 w579066) (show 1 ≤ R by linarith)
  have w886459 := le_mul_of_one_le_right (mul_nonneg w085608 n0) (show 1 ≤ R by linarith)
  have w407511 := mul_le_mul_of_nonneg_left (show t ≤ R by linarith) w085608
  have w215507 := mul_le_mul_of_nonneg_right (w396367.trans r2) (mul_nonneg e0 w085608)
  have w550863 : L ≤ R := by linarith
  rw [← hR]
  linarith

theorem w420516 (wt : w930260) (f1 : w230523.w459039) (r2 : w757445) (ga : w994896) (fr : w098449) (w685942 : w970778) {D : w063846} (C : D.v410370) {M a : ℕ}
    {𝒜 : Fin a → w427199 D.n ℚ} (L : w816164 M 𝒜) : ∃ c : ℝ, 0 ≤ c ∧ ∀ y (k : w870640) [NumberField k] (t : ℝ), C.w231743 k y → w654877 k (w839332 C y) t →
      ∀ x ∈ D.X, w810138.w478944 (C.θ 3 y) (C.θ 3 x) → ∃ (k' : w870640) (_ : NumberField k'), (∀ c₀ j, v066965 C M 𝒜 c₀ x j ∈ k') ∧
        w909225 k' + finrank ℚ k' ≤ c * (w909225 k + t + (finrank ℚ k : ℝ) ^ 2) := by
  classical
  have w654583 := v395425 L
  obtain ⟨N, w314287, hN⟩ := fr D C M L.1 w654583
  obtain ⟨Δ, hΔ⟩ := v302180 D L.1
  obtain ⟨c, c0, hc⟩ := v791119 w685942 wt f1
  haveI := adjoin.finiteDimensional (C.base M L.1 w654583).2.isIntegral
  haveI : NumberField ℚ⟮C.ζ M⟯ := {}
  obtain ⟨S, hS⟩ : ∃ S : Finset (Unit → ℂ), ∀ σ : ℂ ≃+* ℂ, (fun _ => σ (C.ζ M)) ∈ S := by
    obtain ⟨P, P0, hP⟩ := (C.base M L.1 w654583).2
    exact ⟨(P.aroots ℂ).toFinset.image fun z _ => z, fun σ => Finset.mem_image.2 ⟨σ (C.ζ M), Multiset.mem_toFinset.2
      (Polynomial.mem_aroots.2 ⟨P0, (Polynomial.aeval_algHom_apply (σ : ℂ →+* ℂ).toRatAlgHom _ P).trans (by rw [hP, map_zero])⟩), rfl⟩⟩
  have w492572 := Int.natAbs_pos.2 (discr_ne_zero ℚ⟮C.ζ M⟯)
  have w553964 : ∀ q : ℕ, 0 ≤ Real.log q := Real.log_natCast_nonneg
  have v1 : ∀ (O : ValuationSubring ℂ) (q : ℕ), O.valuation (q : ℂ) ≤ 1 := fun O q => (O.valuation_le_one_iff _).2 (natCast_mem O q)
  refine ⟨1 + c * (S.card : ℝ) ^ 2 + S.card * Real.log ((discr ℚ⟮C.ζ M⟯).natAbs : ℕ) + c * ((S.card : ℝ) * Δ.card) ^ 2 + Δ.card +
    Δ.card * Real.log N + S.card * Δ.card, by have := w553964 N; have := w553964 (discr ℚ⟮C.ζ M⟯).natAbs; positivity,
    fun y k _ t I w757149 x m p => ?_⟩
  obtain ⟨k₁, _, l1, w617143, d1, w747348⟩ := hc k Unit (fun _ => C.ζ M) S _ _ _ le_rfl (fun σ _ => hS σ) ((wt k).2.1 _ w492572)
    fun O q σ τ qp v w711549 _ _ e ne => by
      obtain ⟨u, hu⟩ := Int.natCast_dvd.1 (r2 _ q O σ qp v w711549 ⟨_, mem_adjoin_simple_self ℚ _, fun z => ne fun i => (e i).trans z⟩)
      rw [hu, Nat.cast_mul, map_mul]
      exact (mul_le_of_le_one_right' (v1 O u)).trans_lt v
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((w462446 C).model.ne x m)
  have key : ∀ σ : ℂ ≃+* ℂ, (∀ b ∈ k₁, σ b = b) → ∃ γ ∈ D.w499190 3,
      w810138.F.v089376 D.X (C.θ M) σ x (v089970 γ x) ∧ ∀ c₀ j, σ (v066965 C M 𝒜 c₀ x j) = v066965 C M 𝒜 c₀ (v089970 γ x) j := fun σ s => by
    have w966821 := s _ (w617143 ())
    have w209388 := s _ (l1 I.2.2.1)
    obtain ⟨γ, g, u, a1, a2⟩ := w374647 C L.1 w654583 w209388 w966821 m n1 fun i =>
      s _ (l1 (Set.mem_of_eq_of_mem (w772619 p c₁ i) (I.2.2.2 i c₁)))
    exact ⟨γ, g, (C.ex M σ L.1 w654583 w966821).2 _ _ _ a1 a2, ga D C M a 𝒜 σ x _ u L w209388 w966821 a1 a2⟩
  obtain ⟨k₂, w086941, -, w020316, d2, w583709⟩ := hc k₁ _ (fun j : _ × _ => v066965 C M 𝒜 j.1 x j.2)
    (Δ.image fun δ j => v066965 C M 𝒜 j.1 (v089970 δ x) j.2) _ _ _ Finset.card_image_le
    (fun σ s => by
      obtain ⟨γ, g, -, h⟩ := key σ s
      obtain ⟨δ, d1, d2, d3⟩ := hΔ γ g
      refine Finset.mem_image.2 ⟨δ, d1, funext fun j => ?_⟩
      rw [h, ← w796925 C L d3 (w308752 d2 m), ← w964983.P.w963817, inv_mul_cancel_right])
    (w359202 wt (((wt k).2.2.2 k₁ _ t 0 l1).1 w757149) ((wt k₁).2.1 N w314287)) fun O q σ τ _ _ w711549 al s e ne => by_contra fun h' => by
      obtain ⟨γ, g, j, h⟩ := key τ s
      obtain ⟨s, s1, s2⟩ := w372730 O ((C.base M L.1 w654583).1.model.ne x m)
      have w285131 := hN x m γ g O s ((v1 O N).eq_or_lt.resolve_right fun z => h' (.inr z))
        (fun ⟨t, t1, t2, w823203⟩ => h' (.inl ⟨t, by simpa only [w772619 p] using t1, (w854379 p t).1 t2,
          by simpa only [w772619 p] using w823203⟩)) s1 ((w949594 j s).2 s1) fun i => ⟨s2 i, by
            rw [← w217535 j, show τ (v343061 (C.θ M) s x i) = σ (v343061 (C.θ M) s x i) from e (s, .inl i)]
            exact w711549 _ (al (s, .inl i)) (s2 i)⟩
      exact ne fun i => (h i.1 i.2).trans (congrFun (w796925 C L w285131 m i.1) i.2)
  exact ⟨k₂, w086941, fun c₀ j => w020316 (c₀, j), v957874 c0 (Nat.cast_nonneg _) (w553964 _) (Nat.cast_nonneg _) (w553964 _) (w539130 k) (w839249 w757149) (w473141 k)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) d1 d2 w747348 w583709⟩

theorem v952775 {r m R H h u c : ℝ} (w575353 : 0 ≤ r) (m0 : 0 ≤ m) (w588463 : 1 ≤ R) (c0 : 0 ≤ c) (a : r * (m + 1) * R < H) (b : H ≤ r * h)
    (e : u ≤ c * R) : 1 ≤ h ∧ u / h ≤ c * (1 / (m + 1)) := by
  have k : (m + 1) * R < h := lt_of_mul_lt_mul_left ((mul_assoc _ _ _).ge.trans_lt (a.trans_le b)) w575353
  have h1 : 1 ≤ h := (one_le_mul_of_one_le_of_one_le (by linarith) w588463).trans k.le
  refine ⟨h1, ?_⟩
  rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
  exact (mul_le_mul_of_nonneg_right e (by linarith)).trans
    ((by ring : c * R * (m + 1) = c * ((m + 1) * R)).trans_le (mul_le_mul_of_nonneg_left k.le c0))

theorem w268514 (lim : w228282.w719631) (h0 : w228282.w642562.v019152) (wt : w930260) (dq : w810138.w527224.w721935) (f1 : w230523.w459039) (r2 : w757445) : w354506 :=
    fun w467199 plus w499190 ga fr w685942 S D => by
  classical
  generalize S.C D = C
  refine by_contra fun h => ?_
  have h' : ∀ m : ℕ, ∃ (y : w295602 D.n ℝ) (k : w870640) (_ : NumberField k) (ξ : _) (t : ℝ), w830832 C y k ξ ∧ w654877 k (w839332 C y) t ∧
      (Fintype.card (Fin (C.r 3)) : ℝ) ^ 2 * (m + 1) * (w909225 k + t + (finrank ℚ k : ℝ) ^ 2) < ht ξ :=
    fun m => by_contra fun n => h ⟨_, fun y k w086941 ξ t a b => not_lt.1 fun c => n ⟨y, k, w086941, ξ, t, a, b, c⟩⟩
  choose y k w086941 η t hi hr hh using h'
  have ne : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ c, C.θ 3 (y m) c ≠ 0 := .of_forall fun m =>
    Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (hi m).1.1)
  obtain ⟨c₁, n⟩ := Ultrafilter.eventually_exists_iff.1 ne
  obtain ⟨ξ, l⟩ := (lim _ w340002 (hyperfilter ℕ) (fun m => v343061 (C.θ 3) c₁ (y m)) w657967).1
  obtain ⟨p, hp, p1, rfl⟩ := w843952 C dq (fun m => (hi m).1.1) n l
  obtain ⟨M, a, s, 𝒜, c₀, I, w160042, lv, p0, bas, w258717⟩ := plus D C p hp c₁ p1
  obtain ⟨x, w079641, hx⟩ := w117227.lift C lim w499190 n hp p1 l w160042 lv p0
  obtain ⟨c, c0, hc⟩ := w420516 wt f1 r2 ga fr w685942 C lv
  have e1 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), ∃ k' : {k' : w870640 // NumberField k'}, (∀ j, v066965 C M 𝒜 c₀ (x m) j ∈ k'.1) ∧
      @w909225 k'.1 k'.2 + finrank ℚ k'.1 ≤ c * (w909225 (k m) + t m + (finrank ℚ (k m) : ℝ) ^ 2) := hx.mono fun m b =>
    let ⟨k', w145318, u⟩ := hc (y m) (k m) (t m) (hi m).1 (hr m) (x m) b.1 b.2.2
    ⟨⟨k', w145318⟩, u.1 c₀, u.2⟩
  obtain ⟨k', hk⟩ := e1.choice
  have e2 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), 1 ≤ w958879 (v343061 (C.θ 3) c₁ (y m)) ∧
      (@w909225 (k' m).1 (k' m).2 + finrank ℚ (k' m).1) / w958879 (v343061 (C.θ 3) c₁ (y m)) ≤ c * (1 / ((m : ℝ) + 1)) := by
    filter_upwards [hk, n] with m w747348 w583709
    exact v952775 (sq_nonneg _) m.cast_nonneg
      (le_add_of_nonneg_of_le (add_nonneg (w539130 _) (w839249 (hr m))) (one_le_pow₀ (w473141 _))) c0 (hh m)
      ((h0.1 _ (v343061 (C.θ 3) c₁ (y m))).2.2.2 (k m) (η m) (fun z => div_ne_zero w583709 w583709 (congrFun z c₁))
        fun i => ((hi m).2 i).trans (div_div_div_cancel_right₀ w583709 _ _).symm).2 w747348.2
  have pos : ∀ m, 0 < max 1 (w958879 (v343061 (C.θ 3) c₁ (y m))) := fun m => lt_max_of_lt_left one_pos
  let T : w228282.w642562.w334845 := ⟨hyperfilter ℕ, fun m => (k' m).1, fun m => (k' m).2, fun m => max 1 (w958879 (v343061 (C.θ 3) c₁ (y m))), pos,
    squeeze_zero' (.of_forall fun m => div_nonneg (add_nonneg (@w539130 _ (k' m).2) (Nat.cast_nonneg _)) (pos m).le)
      (e2.mono fun m b => by rw [max_eq_right b.1]; exact b.2)
      ((mul_zero c ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).mono_left Nat.hyperfilter_le_atTop)⟩
  obtain ⟨w, hw⟩ : ∃ w : _ → ∀ m, (k' m).1, ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), v066965 C M 𝒜 c₀ (x m) = fun j => (w j m : ℂ) :=
    ⟨fun j m => if b : v066965 C M 𝒜 c₀ (x m) j ∈ (k' m).1 then ⟨_, b⟩ else 0, hk.mono fun m b => funext fun j => by
      simp only [dif_pos (b.1 j)]⟩
  have w694113 : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (fun i => (w (.inr (0, c₁, i)) m : ℂ)) = v343061 (C.θ 3) c₁ (y m) := by
    filter_upwards [hw, hx] with m w747348 w583709
    exact funext fun i => (congrFun w747348 _).symm.trans ((w593362 C w160042 c₀ (x m) i).trans (congrFun w583709.2.1 i))
  have key := w467199 T s _ _ w _ _ _ (fun b => ⟨_, 1, rfl, ?_⟩) (w214809 w079641 hw) bas ⟨c₁, (w593362 C w160042 c₀ p c₁).trans (div_self p1)⟩ w258717
    (1 / 2) one_half_pos
  · obtain ⟨m, w747348, w583709, w462446⟩ := (Eventually.and (f := (hyperfilter ℕ : Filter ℕ)) key (w694113.and e2)).exists
    replace w747348 : w958879 (fun i => (w (.inr (0, c₁, i)) m : ℂ)) ≤ 1 / 2 * max 1 (w958879 (v343061 (C.θ 3) c₁ (y m))) := w747348
    rw [w583709, max_eq_right w462446.1] at w747348
    linarith [w462446.1]
  refine (w694113.and n).mono fun m u => (div_le_one (pos m)).2 (le_max_of_le_right ?_)
  haveI := (k' m).2
  rw [← u.1]
  exact w161048 h0 (w := fun i => w (.inr (0, c₁, i)) m) (Subtype.ext ((congrFun u.1 c₁).trans (div_self u.2))) (I b)

theorem w922490 (a : w481439) (dq : w810138.w527224.w721935) (f1 : w230523.w459039) (r2 : w757445) : w354506 := w268514 a.k.w377134 a.h0 a.wt dq f1 r2

end w175273.R.w715144
