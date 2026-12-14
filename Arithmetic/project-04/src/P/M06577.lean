import P.M00897
import P.M37679
import P.M82708
set_option autoImplicit false
noncomputable section
namespace w258468.w069090.V
open IntermediateField GT w955610 Submodule Set Filter w803620
open w258468.V (v688623 w413139)
open w740347.w196953 (w196953 w033648 w727035 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
theorem w481204 (w676138 : w803620.w846000) (w499190 : w803620.w681056) (cert : w803620.w870198) (init : w803620.w230445) (fin : w803620.w383877) (w102136 : w803620.w108477) (w067502 : w803620.w197272) (w764216 : w803620.w056011) (w085235 : w803620.w397929) (w002291 : w803620.w885326) : w258468.V.w775030 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w971534 w281695 gt W hW M x θ e N w457948 m
  have := w684624 w687479 Ω
  have hm : m = e * (Fintype.card κ + 2) + 1 := rfl
  clear_value m
  have w022064 : range (v688623 t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (adjoin w687479 (range (v688623 t))) Ω := w022064 ▸ tb.isAlgebraic_field
  have m1 : 1 < m := hm ▸ Nat.succ_lt_succ (Nat.mul_pos w457948.pos (Nat.succ_pos _))
  have w130284 := (cert Ω R w971534.fg κ y D w971534 M x θ e N w457948).2
  obtain ⟨V, w951878, hV⟩ : ∃ V : Submodule Ω R, w392597 D m = V ∧ ∀ g, g ∈ V ↔ w161820 D m (fun _ => 1) g := ⟨_, rfl, fun _ => w106561⟩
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
    obtain ⟨C, hC⟩ := w740347.w196953.w023119 p (w740347.w196953.w452652 (W w687479 p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : e * l ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (w553964.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact w731930 p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨G, ?_, fun p g q => (hG p g).1 ((span_mul_span Ω _ _).trans_le (span_le.2 ?_) q)⟩
  swap
  · rintro _ ⟨_, rfl, a, h, rfl⟩
    exact w274113 a h
  rw [w413139, w951878]
  refine ⟨fun p g => (hG p g).2, fun I _ _ L _ _ _ _ ι w857491 => ?_⟩
  have w886459 := w002291 Ω R τ κ t y D w442252 tb w971534 w281695 gt W hW I L ι w857491 V
  obtain ⟨c₁, h₀⟩ := h₀ I
  obtain ⟨M₀, c₀, a1, a2, a3⟩ := v392561 w499190 (v688623 t) al (h₀ L ι w857491)
  rw [w584077, s₀] at a2
  have : ∀ i, ∃ U : Submodule w687479 L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, w767388 w687479 t y ι (m * (e * l + i)) c' (v688623 t) g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, c', u1, w780697, w991243⟩ := v392561 w499190 (v688623 t) al (q L ι w857491)
      exact ⟨U, fun _ => ⟨w413455 i h, u1, by rw [w780697, w584077, w821985], c', wt i ▸ w991243⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 w209780 using this
  have it : ∀ a, ∃ M : Submodule w687479 L, M.FG ∧ (∀ g ∈ M, w767388 w687479 t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) (v688623 t) g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      w803620.w820043 W t y m (e * l) fun p _ C J => ∀ F n, w599178 W y ρ E V K p C J F n → w591806 W ι p (v379560 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨(a3 g q).mono (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono w537404) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(w886459 M₀ w249025 a1).1 E w537404 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, w780697, w991243⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (w886459 M w249025 u1).2 m m1 (e * l) ρ _ _ (v688623 t) K 𝒦 w022064.ge w884758 w209780 w780697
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
end w258468.w069090.V
