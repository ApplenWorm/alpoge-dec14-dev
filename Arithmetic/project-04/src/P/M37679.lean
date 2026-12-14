import P.M67406
import P.M19154
import P.M03370

set_option autoImplicit false
noncomputable section
namespace w803620
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
theorem v021549.w510753 {K : Type} [Field K] [Algebra w687479 K] (h : v021549 w687479 K) : w682062 w687479 K :=
  { w684624 w687479 K with
    fg := h
    reg := fun a p => mem_bot.2 (minpoly.degree_eq_one_iff.1 (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible p.isIntegral))) }
theorem w387038.v099498 {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K} (h : w387038 z D) : w196953 z D :=
  ⟨h.dual, h.tb.1, h.fin, h.v709014⟩
theorem w458578 {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] [DecidableEq κ] {y : κ → R} {D : κ → Derivation Ω R R} (h : w387038 y D) :
    v778588 (D ·) (Option.elim · 1 y) = 1 := by
  rw [v778588, ← Matrix.det_submatrix_equiv_self (Equiv.optionEquivSumPUnit.{0} κ).symm]
  refine Eq.trans (congrArg Matrix.det (show _ = Matrix.fromBlocks 1 0 (.of fun _ => y) 1 from ?_)) (by rw [Matrix.det_fromBlocks_zero₁₂]; simp)
  ext (a | a) (b | b) <;> simp [h.dual, Matrix.one_apply]
theorem w584077 {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I] (ι : I → R →ₐ[Ω] L) {n : ℕ} (g : Fin n → R) :
    span Ω (range fun J : I → Fin n => ∏ i, ι i (g (J i))) = ∏ i, (v657442 Ω g).map (ι i).toLinearMap := by
  simp only [v657442, Submodule.map_span]
  rw [Submodule.prod_span]
  congr 1
  ext a
  rw [Set.mem_fintype_prod]
  refine ⟨fun ⟨J, e⟩ => ⟨_, fun i => ⟨_, ⟨J i, rfl⟩, rfl⟩, e⟩, fun ⟨f, p, e⟩ => ?_⟩
  choose c q r using p
  choose J s using q
  exact ⟨J, (Finset.prod_congr rfl fun i _ => (congrArg (ι i) (s i)).trans (r i)).trans e⟩

section
variable {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
  (W : w696482 w687479) (t : τ → Ω) (y : κ → R) (m N ρ : ℕ) (E V : Submodule Ω R) (K : ℕ → Submodule Ω R) (p : ℕ)
def w599178 [w878349 (W Ω p) (W R p)] (C : w452652 (W R p) →+ w452652 (W R p)) (J : ℕ) (F : ℕ → Submodule (w452652 (W Ω p)) (w452652 (W R p))) (n : ℕ → ℕ) : Prop :=
  F 0 = w199037 _ _ E ∧ ∀ a, n a ≤ ρ ∧ w199037 _ _ E ≤ F a ∧ F a ≤ w199037 _ _ V ∧ w446596 p (w398963 _ ∘ y) C (F a ^ (J - n a) * w199037 _ _ (K (n a))) (F (a + 1)) ∧ (ρ ≤ a → F a = F ρ)
def w534253 (G : Set R) : Prop := ∃ (_ : w878349 (W Ω p) (W R p)) (C : _) (j J : ℕ) (F : _) (n : _), w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧ p = m * j + 1 ∧
  J + N = (m - 1) * j + 1 ∧ w599178 W y ρ E V K p C J F n ∧ G = v379560 W V p (F ρ)
end
theorem w221127 : w796709 := by
  intro w676138 _ pow model cert init fin w102136 w067502 w764216 w085235 w002291 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w971534 w281695 gt W hW
  have := w684624 w687479 Ω
  obtain ⟨M, x, θ, e, N, w457948⟩ := model Ω R w971534.fg κ y D w971534 gt
  obtain ⟨m, hm⟩ : ∃ m, m = e * (Fintype.card κ + 2) + 1 := ⟨_, rfl⟩
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos w457948.pos (Nat.succ_pos _))
  have w130284 := (cert Ω R w971534.fg κ y D w971534 M x θ e N w457948).2
  obtain ⟨V, hV⟩ : ∃ V : Submodule Ω R, ∀ g, g ∈ V ↔ w161820 D m (fun _ => 1) g := ⟨_, fun _ => w106561⟩
  have w249025 : V.FG := by
    obtain ⟨δ, d0, c, n, μ, h⟩ := fin Ω R w971534.fg κ y D w971534 Empty Empty.elim
    refine ((((fg_span ((finite_range y).insert 1)).pow (c * (m + 0 + 1))).mul (w346913 μ)).map (LinearMap.mulLeft Ω (δ ^ (m + 0 + 1))⁻¹)).of_le fun g p =>
      ⟨_, h m 0 g (by simpa only [pow_zero] using (hV g).1 p), inv_mul_cancel_left₀ (pow_ne_zero _ d0) g⟩
  have w971688 := w442252.trans w971534.fg
  obtain ⟨D₀, f₀, -⟩ := (w676138 w687479 Ω w442252 τ t tb).1
  obtain ⟨D', f', -⟩ := (w676138 w687479 R w971688 _ _ (w398686 tb w971534.tb)).1
  obtain ⟨l, K, hl, ch, hK, d, w293545, d0, w635076⟩ := w102136 Ω R w971534.fg κ y D w971534 M x θ e N w457948 τ (fun a => (D' (.inl a)).restrictScalars ℤ) V m (Module.finrank Ω V + 1)
    (fun a c => ⟨_, ((f₀.v929462 f' c).1 a).symm⟩) w249025 (zero_lt_one.trans m1)
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hl ch hK ρV
  have wt : ∀ i, e * (m * l) + i * m = m * (e * l + i) := fun i => by ring
  have sd : ∀ i ≤ ρ, i * m * (Fintype.card κ + 1) ≤ m * l := fun i h => by
    rw [mul_comm i, mul_assoc]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ h).trans hl)
  have w413455 : ∀ i ≤ ρ, (K i).FG := fun i h => (w267339 _ x θ _ _).of_le (hK i h)
  have w884758 := w764216 Ω R τ κ t y D w442252 tb w971534 w281695 gt W hW m m1 (e * l) ρ V K w249025 hV fun i h => ⟨w413455 i h, fun g p => wt i ▸ w130284 _ _ (sd i h) g (hK i h p)⟩
  have ld := w067502 Ω R τ κ t y D w442252 tb w971534 w281695 gt W hW M x θ e N l (K 0) w457948 m hm d w293545 d0 w635076
  obtain ⟨l₀, b₀, n₀, g₀, s₀, t₀, h₀⟩ := init w687479 Ω R τ κ t y D w442252 tb w971534 w281695 gt M x θ e N w457948 (Fintype.card κ + 2) 1 (by omega) _ le_rfl
  choose w988597 w892533 w498638 w763547 w821985 _ hK' using fun i : Fin (ρ + 1) =>
    init w687479 Ω R τ κ t y D w442252 tb w971534 w281695 gt M x θ e N w457948 _ _ (sd i i.is_le) _ (hK i i.is_le)
  have w537404 : w467740 Ω (D ·) x θ (Fintype.card κ + 2) 1 ≤ V := fun g p => (hV g).2 (hm ▸ w130284 _ 1 (by omega) g p)
  have w274113 : ∀ a ∈ range x, θ ^ (Fintype.card κ + 2) * a ∈ w467740 Ω (D ·) x θ (Fintype.card κ + 2) 1 := fun a h => by
    choose J w513829 using fun o : Option κ => w457948.mem (show o.elim 1 y ∈ insert 1 (range y) by
      cases o
      exacts [.inl rfl, .inr ⟨_, rfl⟩])
    rw [w467740, show Fintype.card κ + 2 - 1 * (Fintype.card κ + 1) = 1 by omega, pow_one, pow_one]
    have w : (1 : R) ∈ w850611 Ω (D ·) x := Submodule.subset_span ⟨J, (congrArg _ (funext w513829)).trans (w458578 w971534)⟩
    simpa only [mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ (Fintype.card κ + 2))) w) (show a ∈ v657442 Ω x from Submodule.subset_span h)
  rw [← hm] at h₀
  generalize w467740 Ω (D ·) x θ (Fintype.card κ + 2) 1 = E at ld s₀ w537404 w274113
  have ev := w085235 Ω R τ κ t y D w442252 tb w971534 w281695 gt W hW m m1 (e * l) ρ E V K D' f' w249025 ρV w537404 ch w884758 ld
  obtain ⟨lb, b, -, hb⟩ := ((finite_range b₀).union (finite_iUnion fun i => finite_range (w892533 i))).fin_param
  have w010263 := pow_ne_zero (Fintype.card κ + 2) w457948.ne
  have x1 := w274113 1 (w457948.mem (.inl rfl))
  have := w442252.w510753
  have := w971688.w510753
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, w534253 W t y m (e * l) ρ E V K p G) → w534253 W t y m (e * l) ρ E V K p G) := fun p => by
    by_cases h : ∃ G, w534253 W t y m (e * l) ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨w537404 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨w537404 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG w731930 using key
  have ex : ∀ᶠ p in w727035, p % m = 1 → w534253 W t y m (e * l) ρ E V K p (G p) := by
    filter_upwards [ev, (w740347.w821864.w537204 W hW Ω R).1, (w740347.w821864.w537204 W hW w687479 R).1, (w740347.w821864.w595857 W hW R R).2 _ _ D' f'.v099498, w740347.w821864.w314287.w138166,
      (eventually_ge_atTop (m * (e * l) + 1)).filter_mono (inf_le_left : w727035 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp w553964 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := w740347.w196953.w023119 p (w452652 (W w687479 p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (w553964.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact w731930 p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, w249025, fun z => w010263 (by simpa [z] using x1), w537404, top_unique (w457948.top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun a h =>
    ⟨_, w274113 a h, _, x1, by rw [mul_one, mul_div_cancel_left₀ _ w010263]⟩)), fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι w857491 => ?_⟩
  have w886459 := w002291 Ω R τ κ t y D w442252 tb w971534 w281695 gt W hW I L ι w857491 V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, w767388 w687479 t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule w687479 L, U.FG ∧ span Ω U = ∏ i, (v657442 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, w767388 w687479 t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (w584077 ι g), fun f q => w228733.1
      (Submodule.span_le.2 (range_subset_iff.2 fun J => w228733.2 ((h J).mono le_rfl r)) q)⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_left) (h₀ L ι w857491)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule w687479 L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, w767388 w687479 t y ι (m * (e * l + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, w780697, w991243⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (w892533 i)) _).trans subset_union_right) (q L ι w857491)
      exact ⟨U, fun _ => ⟨w413455 i h, u1, by rw [w780697, w821985], c, wt i ▸ w991243⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 w209780 using this
  have it : ∀ a, ∃ M : Submodule w687479 L, M.FG ∧ (∀ g ∈ M, w767388 w687479 t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      w820043 W t y m (e * l) fun p _ C J => ∀ F n, w599178 W y ρ E V K p C J F n → w591806 W ι p (v379560 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono w537404) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(w886459 M₀ w249025 a1).1 E w537404 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, w780697, w991243⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (w886459 M w249025 u1).2 m m1 (e * l) ρ _ lb b K 𝒦 (t₀.trans (hb ▸ subset_union_left)) w884758 w209780 w780697
      refine ⟨M', v1, fun g q => ⟨(v2 g q).1.mono (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [w991243, v3] with p h h' _ C j J c1 c2 w915672 F n q
      exact h' C j J c1 c2 w915672 _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 w915672 F n q)
  obtain ⟨M, u1, w780697, w991243⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨(w780697 g q).1.mono (by omega) subset_rfl, (w780697 g q).2⟩, ?_⟩
  filter_upwards [w991243, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, w915672, q, w659517⟩ := h' pm
  change w591806 W ι p (G p) M
  rw [w659517, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 w915672 F n q
end w803620
