import P.M56085
import P.M37679
import P.M73307

set_option autoImplicit false
noncomputable section
namespace w803620.w326230
open IntermediateField GT w955610 Submodule Set Filter
open w740347.w196953 (w196953 w033648 w727035 w452652 w398963 w878349 w199037)
open w740347.w821864 (w682062 w696482 v035323)
open w848704 (w687479)
theorem w585856 : w803620.w341982 := by
  intro w676138 w840570 fin w706332 w244467 w609525 w212632 w777485 w988386 Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D μ w442252 tb w971534 w281695 sys W hW
  have := w684624 w687479 Ω
  obtain ⟨m₀, m0, n, s, s0, hs, w648733⟩ := w448229 w706332 w971534 sys.w641148
  obtain ⟨M, a, c, x, θ, yx, top, w010263, a0, c0, hx, ld⟩ := w609525 Ω R τ κ t y D μ w442252 tb w971534 w281695 sys W hW m₀ m0 n s s0 (fun i => (hs i).2) w648733
  obtain ⟨w278660, wK⟩ := w692204 w706332 w971534 w840570 m0 hs hx yx
  replace w278660 := w278660 a
  have m1 : 1 < m₀ * (c * a + 1) := (Nat.succ_lt_succ (Nat.mul_pos c0 a0)).trans_le (Nat.le_mul_of_pos_left _ m0)
  generalize m₀ * (c * a + 1) = m at ld w278660 m1
  obtain ⟨w733626, x', hx'⟩ := sys.fin
  obtain ⟨V, w249025, hV⟩ := w393216 w706332 w971534 fin hx' m
  have w971688 := w442252.trans w971534.fg
  obtain ⟨D₀, f₀, -⟩ := (w676138 w687479 Ω w442252 τ t tb).1
  obtain ⟨D', f', -⟩ := (w676138 w687479 R w971688 _ _ (w398686 tb w971534.tb)).1
  obtain ⟨c', d, d0, hc⟩ := w244467 Ω R M x θ w010263 (yx (.inl rfl)) top τ (fun a => (D' (.inl a)).restrictScalars ℤ) V (Module.finrank Ω V + 1) (fun a c => ⟨_, ((f₀.v929462 f' c).1 a).symm⟩) w249025
  have ρV := Nat.lt_add_one (Module.finrank Ω V)
  generalize Module.finrank Ω V + 1 = ρ at hc ρV
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * Fintype.card κ * ρ + c' + 1 := ⟨_, rfl⟩
  obtain ⟨K, ch, hK, w635076⟩ := hc (m * q)
  replace ld := ld q d d0 (K 0) w635076
  have w579066 : ∀ i, 0 < m * (m₀ * c * q + i) := fun i => Nat.mul_pos (by omega) ((Nat.mul_pos (Nat.mul_pos m0 c0) (by omega)).trans_le (Nat.le_add_right _ _))
  have w213522 : ∀ i ≤ ρ, ∀ g ∈ K i, w141995 D μ.v122109 (m * (m₀ * c * q + i)) (fun _ => 1) g ∧ w345036 D (m * (m₀ * c * q + i)) g := fun i h g p =>
    wK (m * q) c' (m * i) _ (by
      rw [hq, mul_add, mul_add, mul_left_comm]
      exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_add_right _ _)) (by ring) (w579066 i) g (hK i h p)
  generalize m₀ * c * q = N at ld w579066 w213522
  have w413455 : ∀ i ≤ ρ, (K i).FG := fun i h => ((fg_span_singleton _).mul ((w346913 x).pow _)).of_le (hK i h)
  have w884758 := w212632 Ω R τ κ t y D μ w442252 tb w971534 w281695 sys W hW m m1 N ρ V K w249025 hV fun i h => ⟨w413455 i h, fun g p => (w213522 i h g p).1⟩
  have init : ∀ w > 0, ∀ U : Submodule Ω R, U.FG → (∀ g ∈ U, w141995 D μ.v122109 w (fun _ => 1) g ∧ w345036 D w g) → ∃ (l : ℕ) (b : Fin l → Ω) (n : ℕ) (g : Fin n → R), v657442 Ω g = U ∧
      ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, w225957 w687479 Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, w122644 w687479 μ t y ι w c b (∏ i, ι i (g (J i))) := fun w h U f p => by
    obtain ⟨n, g, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 f
    obtain ⟨l, b, r⟩ := sys.w957393 w h n g fun i => p _ (e.le (Submodule.subset_span ⟨i, rfl⟩))
    exact ⟨l, b, n, g, e, r⟩
  obtain ⟨l₀, b₀, n₀, g₀, s₀, h₀⟩ := init m (by omega) _ (((fg_span_singleton _).mul (w346913 s)).mul ((w346913 x).pow _)) w278660
  choose w988597 w892533 w498638 w763547 w821985 hK' using fun i : Fin (ρ + 1) => init _ (w579066 i) _ (w413455 i i.is_le) (w213522 i i.is_le)
  have w274113 : ∀ g ∈ range s, θ ^ a * g ∈ span Ω {θ ^ a} * v657442 Ω s * v657442 Ω x ^ a := fun g h => by
    simpa only [one_pow, mul_one] using Submodule.mul_mem_mul (Submodule.mul_mem_mul (mem_span_singleton_self (θ ^ a)) (show g ∈ v657442 Ω s from Submodule.subset_span h))
      (Submodule.pow_mem_pow _ (show 1 ∈ v657442 Ω x from Submodule.subset_span (yx (.inl rfl))) a)
  generalize span Ω {θ ^ a} * v657442 Ω s * v657442 Ω x ^ a = E at ld s₀ w278660 w274113
  have w537404 : E ≤ V := fun g p => (hV g).2 (w278660 g p).1
  have w465394 : E ≠ ⊥ := fun z => s0 (funext fun i => (mul_eq_zero.1 ((Submodule.mem_bot Ω).1 (z.le (w274113 _ ⟨i, rfl⟩)))).resolve_left (pow_ne_zero a w010263))
  have w926895 : w194778 Ω (E : Set R) := top_unique (w648733.ge.trans (IntermediateField.adjoin.mono _ _ _ fun _ ⟨g, p, g', p', e⟩ =>
    ⟨_, w274113 g p, _, w274113 g' p', e.trans (mul_div_mul_left _ _ (pow_ne_zero a w010263)).symm⟩))
  have ev := w777485 Ω R τ κ t y D μ w442252 tb w971534 w281695 sys W hW m m1 N ρ E V K D' f' w249025 ρV w537404 ch w884758 ld
  obtain ⟨lb, b, -, hb⟩ := (((finite_range t).union (finite_range b₀)).union (finite_iUnion fun i => finite_range (w892533 i))).fin_param
  have := w442252.w510753
  have := w971688.w510753
  have key : ∀ p, ∃ G : Set R, (∀ g, (g ∈ E → g ∈ W R p → g ∈ G) ∧ (g ∈ G → g ∈ V ∧ g ∈ W R p)) ∧
      ((∃ G, w534253 W t y m N ρ E V K p G) → w534253 W t y m N ρ E V K p G) := fun p => by
    by_cases h : ∃ G, w534253 W t y m N ρ E V K p G
    · obtain ⟨G, h⟩ := h
      refine ⟨G, ?_, fun _ => h⟩
      obtain ⟨_, C, j, J, F, n, -, -, -, q, rfl⟩ := h
      exact fun g => ⟨fun a c => ⟨w537404 a, c, (q.2 ρ).2.1 (Submodule.subset_span ⟨g, a, rfl⟩)⟩, fun a => ⟨a.1, a.2.1⟩⟩
    · exact ⟨{g | g ∈ E ∧ g ∈ W R p}, fun g => ⟨And.intro, fun a => ⟨w537404 a.1, a.2⟩⟩, fun a => (h a).elim⟩
  choose G hG w731930 using key
  have ex : ∀ᶠ p in w727035, p % m = 1 → w534253 W t y m N ρ E V K p (G p) := by
    filter_upwards [ev, (w740347.w821864.w537204 W hW Ω R).1, (w740347.w821864.w537204 W hW w687479 R).1, (w740347.w821864.w595857 W hW R R).2 _ _ D' f'.v099498, w740347.w821864.w314287.w138166,
      (eventually_ge_atTop (m * N + 1)).filter_mono (inf_le_left : w727035 ≤ atTop)] with p a ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp w553964 h
    obtain ⟨D₁, fr, -⟩ := c
    obtain ⟨C, hC⟩ := w740347.w196953.w023119 p (w452652 (W w687479 p)) _ _ _ D₁ pp fr
    have e1 : p = m * (p / m) + 1 := h ▸ (Nat.div_add_mod p m).symm
    have e2 : N ≤ (m - 1) * (p / m) + 1 := ((Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (w553964.trans_eq e1)) (by omega)).trans
      (Nat.le_mul_of_pos_left _ (by omega))).trans (Nat.le_succ _)
    obtain ⟨F, n, q⟩ := a C _ _ hC e1 (Nat.sub_add_cancel e2)
    exact w731930 p ⟨_, _, C, _, _, F, n, hC, e1, Nat.sub_add_cancel e2, q, rfl⟩
  refine ⟨m, m1, (Fintype.card τ + 1) * m, lb, b, E, V, G, w249025, w465394, w537404, w926895, fun g => (hV g).1, hG, fun I _ _ L _ _ _ _ ι w857491 => ?_⟩
  have w886459 := w988386 Ω R τ κ t y D μ w442252 tb w971534 w281695 sys W hW I L ι w857491 V
  have gen : ∀ {n w c l' : ℕ} {b' : Fin l' → Ω} (g : Fin n → R), range b' ⊆ range b → (∀ J : I → Fin n, w122644 w687479 μ t y ι w c b' (∏ i, ι i (g (J i)))) →
      ∃ U : Submodule w687479 L, U.FG ∧ span Ω U = ∏ i, (v657442 Ω g).map (ι i).toLinearMap ∧ ∀ f ∈ U, w122644 w687479 μ t y ι w c b f := fun g r h =>
    ⟨_, fg_span (finite_range _), (span_span_of_tower _ _ _).trans (w584077 ι g), fun f q => w991274 w706332 (forall_mem_range.2 fun J => w262274 (h J) le_rfl r) q⟩
  obtain ⟨c₀, h₀⟩ := h₀ I
  obtain ⟨M₀, a1, a2, a3⟩ := gen g₀ (hb ▸ subset_union_right.trans subset_union_left) (h₀ L ι w857491)
  rw [s₀] at a2
  have : ∀ i, ∃ U : Submodule w687479 L, i ≤ ρ → (K i).FG ∧ U.FG ∧ span Ω U = ∏ j, (K i).map (ι j).toLinearMap ∧ ∃ c', ∀ g ∈ U, w122644 w687479 μ t y ι (m * (N + i)) c' b g := fun i => by
    by_cases h : i ≤ ρ
    · obtain ⟨c, q⟩ := hK' ⟨i, Nat.lt_succ_of_le h⟩ I
      obtain ⟨U, u1, w780697, w991243⟩ := gen _ (hb ▸ (subset_iUnion (fun i => range (w892533 i)) _).trans subset_union_right) (q L ι w857491)
      exact ⟨U, fun _ => ⟨w413455 i h, u1, by rw [w780697, w821985], c, w991243⟩⟩
    · exact ⟨⊥, fun a => (h a).elim⟩
  choose 𝒦 w209780 using this
  have it : ∀ a, ∃ M : Submodule w687479 L, M.FG ∧ (∀ g ∈ M, w122644 w687479 μ t y ι m (max (c₀ - a) ((Fintype.card τ + 1) * m)) b g ∧ g ∈ ∏ i, V.map (ι i).toLinearMap) ∧
      w820043 W t y m N fun p _ C J => ∀ F n, w599178 W y ρ E V K p C J F n → w591806 W ι p (v379560 W V p (F a)) M := fun a => by
    induction a with
    | zero =>
      refine ⟨M₀, a1, fun g q => ⟨w262274 (a3 g q) (le_max_left _ _) subset_rfl, Finset.prod_le_prod' (fun i _ => Submodule.map_mono w537404) (a2.le (Submodule.subset_span q))⟩, ?_⟩
      filter_upwards [(w886459 M₀ w249025 a1).1 E w537404 a2] with p h _ C j J _ _ _ F n q
      rw [q.1]
      exact h
    | succ a ih =>
      obtain ⟨M, u1, w780697, w991243⟩ := ih
      obtain ⟨M', v1, v2, v3⟩ := (w886459 M w249025 u1).2 m m1 N ρ _ lb b K 𝒦 (hb ▸ subset_union_left.trans subset_union_left) w884758 w209780 w780697
      refine ⟨M', v1, fun g q => ⟨w262274 (v2 g q).1 (by omega) subset_rfl, (v2 g q).2⟩, ?_⟩
      filter_upwards [w991243, v3] with p h h' _ C j J c1 c2 w915672 F n q
      exact h' C j J c1 c2 w915672 _ (q.2 a).1 _ (q.2 a).2.2.1 _ (q.2 (a + 1)).2.2.1 (q.2 a).2.2.2.1 (h C j J c1 c2 w915672 F n q)
  obtain ⟨M, u1, w780697, w991243⟩ := it (c₀ + ρ)
  refine ⟨M, u1, fun g q => ⟨w262274 (w780697 g q).1 (by omega) subset_rfl, (w780697 g q).2⟩, ?_⟩
  filter_upwards [w991243, ex] with p h h' pm
  obtain ⟨_, C, j, J, F, n, c1, c2, w915672, q, w659517⟩ := h' pm
  rw [w659517, ← (q.2 _).2.2.2.2 (Nat.le_add_left ρ c₀)]
  exact h C j J c1 c2 w915672 F n q
end w803620.w326230
