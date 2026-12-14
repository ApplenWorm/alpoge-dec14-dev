import P.M51876
import P.M77754

noncomputable section

namespace w439130.w618655

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open w893729.v425721 (w691979)
open scoped Classical

namespace w752228

structure w478944 where
  S : v088177
  (n J a n' : ℕ)
  (A₀ ε : ℝ)
  p : Fin n' → MvPolynomial (Fin S.s) ℤ
  hp : ∀ j, w467944 (p j) ≤ a
  le : S.s ≤ S.L ∧ S.r ≤ S.L ∧ n' ≤ S.L ∧ S.L' ≤ S.L * S.m * S.L + S.L
  le' : S.M ≤ S.L * S.L * (S.L + 1) * S.L ∧ S.M' ≤ S.L * S.L * (S.L' + 1) * S.L ∧ S.M₁ ≤ S.L * S.L * (S.L₁ + 1) * S.L

def w478944.v233583 (π : w478944) : ℕ × ℝ × w639696 :=
  (π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m + π.a, π.A₀, v874003 π.ε)

instance : v074912 w478944 := ⟨fun π => sz π.v233583⟩

def w478944.v670591 (π : w478944) : ℝ := π.ε / (Nat.card (v810589 π.S π.n) * (π.A₀ + 1) + 1)

theorem w420932 : w733139 w478944.S ∧ w733139 w478944.n ∧ w733139 w478944.J ∧ w733139 w478944.a ∧ w733139 w478944.n' ∧ w733139 fun π : w478944 => π.v670591⁻¹ := by
  have k : w733139 w478944.v233583 := w733139.id' (α := w478944)
  have t {f : w478944 → ℕ} (h : ∀ π : w478944, f π ≤ π.S.g + π.n + π.S.n₀ + π.S.n₁ + π.S.A + π.S.L + π.S.L₁ + π.J + π.S.m +
    π.a) : w733139 f := k.v206528.v558824 h
  have L : w733139 fun π : w478944 => π.S.L := t fun _ => by omega
  have L₁ : w733139 fun π : w478944 => π.S.L₁ := t fun _ => by omega
  have m : w733139 fun π : w478944 => π.S.m := t fun _ => by omega
  have L' : w733139 fun π : w478944 => π.S.L' := w733139.v558824 (by fun_prop) fun π => π.le.2.2.2
  have M : w733139 fun π : w478944 => π.S.M := w733139.v558824 (by fun_prop) fun π => π.le'.1
  have M' : w733139 fun π : w478944 => π.S.M' := w733139.v558824 (by fun_prop) fun π => π.le'.2.1
  have M₁ : w733139 fun π : w478944 => π.S.M₁ := w733139.v558824 (by fun_prop) fun π => π.le'.2.2
  have n : w733139 w478944.n := t fun _ => by omega
  have S : w733139 w478944.S := ((((((k.v206528.add L).add L).add L').add M).add M').add M₁).w614719 fun π => by
    have := π.le
    rw [w046968, w214079, w478944.v233583]
    omega
  refine ⟨S, n, t fun _ => by omega, t fun _ => by omega, L.v558824 fun π => π.le.2.2.1, ?_⟩
  simp only [w478944.v670591, inv_div]
  exact (((w885036 S n).2.v508012.w284828 (k.snd.v206528.w896357 (.const 1))).w896357 (.const 1)).w293518 k.snd.snd

theorem v900321 {k : Type} [Field k] {S : v088177} (z : v037641 k S) : z.v251885 (⊤ : Subfield k) := by
  simp [v037641.v251885, v476208.v251885]

theorem v668078 (ol : v119115) (w851052 : w013036) (wl : w243578) (w344810 : v722125) (gt : w020773) (w032096 : v743419) (w130284 : w386538.w868191)
    (w281695 : w386538.w207321) : ∃ B : ℕ → ℕ, w733139 B ∧ ∀ π : w478944, 0 < π.v670591 → w386538.w670288 π.S.g π.S.n₀ π.S.n₁ π.S.A →
      ∀ (σ : w687479 →+* ℂ) (c : v810589 π.S π.n → w687479) (z : v037641 w687479 π.S), v667774 π.p (σ ∘ Sum.elim c (v724479 z)) →
        v010040.w066914 fun E _ _ _ => ∀ T : Ext E, (∀ i, w231743 E (c i)) → z.v251885 (algebraMap E w687479).fieldRange →
          v869863 T (fun v => z.w768158 π.J v) ∧
            -(finrank ℚ E * (π.v670591 * ht c + B (sz π.v233583))) ≤ T.v333875 fun v => z.w768158 π.J v := by
  obtain ⟨S, n, J, a, n', w485201⟩ := w420932
  obtain ⟨C, w225942, hC⟩ := w851052.transfer w478944 (fun π => v810589 π.S π.n ⊕ v167553 π.S) (fun π => v810589 π.S π.n) (fun _ => .inl)
    (fun π => v667774 π.p) (w885036 S n) (w863380 w851052 wl S n n' a w478944.p w478944.hp) (fun π => v879284 w851052 wl w032096 w344810 π.p) _ w478944.v670591
    (gt w478944 _ w478944.S (fun π => (v114596 π.S).map .inr) w478944.J S J) w485201
  obtain ⟨B, w144969, -, hB⟩ := w225942.bound
  refine ⟨B, w144969, fun π h0 hn σ c z hR E _ _ _ T hc hz => ?_⟩
  obtain ⟨h1, h2⟩ := hC π h0 (fun L τ hL x ⟨ht, C, _, _, X, e, _, f, Q, o, hx⟩ => by
    simp only [w513575 x _ hx]
    refine w281695 _ ℂ C.K _ o L τ π.J π.n' π.p hL hn ht ?_
    obtain ⟨n, n0, h⟩ := (w130284 ℂ ⊤ _ (w996675 (x ∘ .inl) X e f Q).v952775 π.J (v900321 _)).1
    have := (ol.term.w453110 ℂ L ℂ τ hL (.id ℂ)).1 ⊤ _ h
    have h2 := (ol.w537204.w246212.mean L ℂ τ hL).map₂ (fun a _ => (n : ℝ)⁻¹ * a) _ _ (by simp) this this
    simp only [ne_eq, Nat.cast_eq_zero, n0, not_false_eq_true, inv_mul_cancel_left₀] at h2
    exact h2) σ _ hR E T (by
      rintro (i | i)
      exacts [hc i, RingHom.mem_fieldRange.mp (w408226 hz i)])
  refine ⟨h1, le_trans (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) h2⟩
  exact add_le_add le_rfl ((le_abs_self _).trans (hB π))

end w752228

open w752228 w893729.v999155.w386538 in
theorem w758354 : w713101 := by
  intro ol w851052 wlo wf wl w344810 en li gt
  have ⟨k, w408590, v, hp, t, sp⟩ := ol
  have re := w678756 k.w482450 v.w308158
  have w613781 := w596270 k.w482450 v.w762185 re (w135442 k.w482450 v re) (w695315 k.w482450 v v.w801561 (w045527 v.poly) re)
  have no := w779101 t.w581994 w613781
  have ce := w495957 wlo.1 t w613781 (w323087 k.w482450 t re)
  have w456816 := w114963 k.w482450 re
  have ta := w632877 t.w581994
  have w592866 := w862626 v.w762185 hp
  have w886839 := v645221 t.w581994 w613781 no ce w456816 w592866 (w346445 k.w482450 v.w308158 t.w581994)
  have w032096 := w631961 wlo.1 sp w613781 (w331569 k.w482450 v.w308158) no
  obtain ⟨B, w144969, hB⟩ := w752228.v668078 ol w851052 wl w344810 gt w032096 (w350234 t (w287711 t) (w008882 t (w287711 t)))
    (w281695 k w408590 wlo.1 wlo.2.2.1 wf ce w456816 ta (w840084 k.w482450) (w501935 k.w246212 wlo.2.1 t w613781))
  refine ⟨fun x => B (sz x), (w144969.comp (w733139.size .id')).v508012, ?_⟩
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε a ha
  refine ⟨_, rfl, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf hL hV hb hs f w477261 => ?_⟩
  have h (c : w386538.v520023 g n n₀ n₁ N L₁ J m s r n' A₀ p) (hE : ∀ t, w231743 c.E (c.a t)) :
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) +
        (B (sz (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, v874003 ε)) : ℝ) + ε * c.h) := by
    have hN := c.fixed.card
    have hr := c.w277042.1
    obtain ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := v960740 sp en no w687479 c.K g n₀ n₁ m s r N N _ L₁
      c.C.z c.X c.b c.e c.u c.fixed hm (w576804 hN m).1 ((w576804 hN m).2 _ hL) A c.q c.c
      fun ν => ⟨(c.hc ν).1, fun w hw => ((c.hc ν).2 w hw).1⟩
    obtain ⟨h1, h2⟩ := c.upper A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ _ rfl hD
    have le (L : ℕ) : s * s * (L + 1) * v957260 c.X ≤ N * N * (L + 1) * N := by gcongr <;> omega
    let π : w478944 := ⟨⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩, n, J, a, n', A₀, ε, p, ha,
      ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, le_rfl⟩,
      hM.trans (le _), hM'.trans (le _), hM₁.trans (le _)⟩
    obtain ⟨h3, h4⟩ := w194980.swap _ (fun ν w i => ∑ j, w683317 (S := π.S) c.a ν w i j • c.e w j) (fun ν w hw => by
      funext i
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w683317, dite_eq_left hw]
      rfl) hD
    obtain ⟨τ, hR⟩ := w431243 li (w886986 sp) (w301201 sp) ta (S := π.S) (c := c.a) (p := p) c.C.w284285.1 c.w277042
      ⟨w755492 c.C.w284285, c.X, c.e, c.fixed, Sum.elim f f₁, Sum.elim Q (Sum.elim Q' Q₁), h3,
        congrArg v724479 h4.symm⟩
    obtain ⟨h5, w911673, h7⟩ := c.w842995 hp (w289224 hp w592866) hA
    set κ : ℝ := Fintype.card (w386538.w851305 g n n₀ n₁ s r) * (A₀ + 1) with hκ
    have w336326 : 0 ≤ κ := by positivity
    have he : π.v670591 = ε / (κ + 1) := by rw [w478944.v670591, Nat.card_eq_fintype_card]
    obtain ⟨w376869, w004267⟩ := hB π (he ▸ by positivity) hn τ c.a _ hR c.E c.T hE h1
    rw [← mul_assoc, ← hκ] at h7
    have w754179 : π.v670591 * ht c.a ≤ ε * (c.C.H + 1 + c.h) := by
      rw [he, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h7.trans (by nlinarith)) hε.le
    have w206190 := mul_le_mul_of_nonneg_left w754179 (Nat.cast_nonneg (finrank ℚ c.E))
    have h12 := (add_le_add w004267 le_rfl).trans (h2 w376869)
    change _ ≤ _ + _ * (_ + (B (sz π.v233583) : ℝ) + _)
    linarith
  have w156263 : v359387 X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim w687479 K X m (hf.w236986 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, w477261⟩
    rw [Set.finrank, w477261, h3 hm, hf.w236986, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := w032096 w687479 K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (w576804 hf.card m).1
    ((w576804 hf.card m).2 _ hL) f f₁ w156263 hV.1
  let a₀ : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) → w687479 :=
    Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b fun t => u t.1 t.2)
  refine ⟨Z' ∪ Z ∪ Finset.univ.image a₀, fun E _ _ _ T c q h' y l w512847 hc hq hu hy hl hvol hinf hfin => ?_⟩
  have h₀ (i) : w231743 E (a₀ i) := w512847 _ (by simp)
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.v333875 y, T.v333875 l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩ ?_
  · have := (algebraMap E w687479).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD w398159
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E w687479).fieldRange (fun a ha => w512847 a (by simp [ha])) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD w398159
    subst hD
    have h4 := w886839 E T ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l w398159
      le_rfl w156263 hV (fun a ha => w512847 a (by simp [ha])) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩
  · rintro (t | t | t | t | t)
    exacts [h₀ (.inl t), h₀ (.inr (.inl t)), h₀ (.inr (.inr t)), ⟨_, rfl⟩, ⟨_, rfl⟩]

end w439130.w618655
