import P.M14352

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w803503
open Matrix w581521.w933418 w128585 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v974137.T
open w397618 (w534253 w057085 Is w954675)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {T : w534253} {o : w057085 T D} {m : T.w558391} {ε : m.κ ≃ Fin (C.r 3)} {W : w128585 D C s K}
  {ψ : W.F ≃+* T.F} {i : Fin (C.r 3)} {M p : ℕ} {b : W.F} {x : T.X} {y y' : w295602 D.n ℝ} {B : Subgroup T.G} {V : ValuationSubring ℂ}
  {l N : ℕ} {H : w692049.w555103 s.N l} (A : W.w706838 H N)
section
include A
theorem w426061 (n : W.ζ 1 i = 0) (h : b ∈ W.w473227 (W.Z V.toSubring i)) : b ∈ w167885.w220534 W.F V.toSubring := by
  have : IsAlgClosed w340002 := IsAlgClosure.isAlgClosed ℚ
  replace h := w768119 (w319990 le_rfl fun l => by rw [w128585.f, n, div_zero]; exact zero_mem _) h
  obtain ⟨c, e⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := w340002) (K := integralClosure w340002 W.F)).2 ⟨b, isIntegral_trans
    (A := integralClosure w340002 W.F) b (w079515 (S' := (integralClosure w340002 W.F).toSubring) (w647731 fun c _ => Subalgebra.algebraMap_mem _ c) h)⟩
  obtain rfl : algebraMap _ _ c = b := congrArg Subtype.val e
  obtain ⟨y, k, -⟩ := A.den ∅
  exact w167885.w320738 ((A.w688498 k c).int (S := w167885.w220534 _ _) (fun _ ⟨c', a, e⟩ => ⟨_, a, e ▸ A.w688498 k c'⟩) h)
theorem w466273 (n : W.ζ 1 i ≠ 0) (k : y ∈ D.X) (h : ∀ l, W.f i l ∈ W.L y) : C.θ 3 y i ≠ 0 :=
  let ⟨l, z⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y k)
  (div_ne_zero_iff.1 ((A.w674406 k z i).v164908 (div_ne_zero n ((A.reg y k l).1 z).1) (by rw [w128585.f, inv_div]; exact h l))).1
variable (t : w445784 o m ε W ψ) (w318025 : w262357)
include t w318025
theorem w646014 {d} (h : ∀ g, w940399 D D d (o.mat g) → m.v463352 V m g) (α) (k : w940399 D D d α) (i r : Fin (C.r 3)) :
    W.ζ α r / W.ζ 1 i ∈ W.w473227 (W.Z V.toSubring i) := by
  by_cases n : W.ζ 1 i = 0
  · rw [n, div_zero]; exact zero_mem _
  obtain ⟨g, rfl⟩ := (o.inj.2 α).2 ⟨d, k⟩
  exact (w318025 D C s K T o m ε W ψ l H N t V i n _).2.1.2 ⟨1, _, ((h g k).1 _).1 (by rw [v074746]; exact m.w152723 bot_le (m.w643224 _ _)),
    w230087 (m.w617143 (ε.symm r)), by rw [pow_one]; exact w972899 t n g r⟩
theorem w225675 (w113447 : v169275.w161820 m V p) (i : Fin (C.r 3)) : W.B V.toSubring 3 i ≤ W.Z V.toSubring i := fun b h => by
  by_cases n : W.ζ 1 i = 0
  · exact le_sup_left (a := w167885.w220534 _ _) (w426061 A n h.2)
  have d := w318025 D C s K T o m ε W ψ l H N t V i n b
  obtain ⟨j, f, a, e⟩ := (d.2.2 3 m.Γ w218894 t.is.1.w499190).1 h
  obtain ⟨-, _, _, _, -, g⟩ := w113447
  exact d.1.2 ⟨j, f, g.v308409 (m.w708764.1 a).1 (m.w708764.1 a).2, e⟩
theorem w711549 (w733006 : v169275.w211167) (w113447 : v169275.w161820 m V p) {σ u Φ Ψ} (lv : w143928 M) (L : w701186.w816164 (D' := D) o 1 M B) (q : m.v080436 B) (w209388 : σ (C.ζ 3) = C.ζ 3)
    (mk : C.w180751 σ y y' u) (cg : w217210 (3 * M) (u (3 * M)) 1) (w007888 : T.w926396 σ Φ) (mv : ∀ x x' w, C.w180751 σ (w701186.v749107 o 1 x) (w701186.v749107 o 1 x') w →
      w217210 (3 * M) (w (3 * M)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.w737117 σ Φ B x x')
    (st : ∀ f ∈ m.B V B, Φ f ∈ m.B V B ∧ ∀ w, m.v878938 V w → w.valuation (T.ι (Φ f - f)) < 1) (pt : m.w300491 V x) (act : W.w696799 σ u Ψ)
    (hb : b ∈ W.B V.toSubring M i) : ∃ n : ℕ, (Ψ b - b) ^ n / p ∈ W.B V.toSubring M i := by
  by_cases n : W.ζ 1 i = 0
  · obtain ⟨c, a, rfl⟩ := w426061 A n hb.2
    have hf := m.w152723 q.le (m.w320738 a)
    obtain ⟨k, g, hg, e, -⟩ := w348610 w733006 w113447 (sub_mem (st _ hf).1 hf) (st _ hf).2
    refine ⟨k, A.w723442 lv.2 (le_sup_left (a := w167885.w220534 _ _) ⟨(v728589 σ c - c) ^ k / p, ?_, by
      rw [act.cs c (v728589 σ c) rfl, map_div₀, map_pow, map_sub, map_natCast]⟩)⟩
    replace e := congrArg (T.ev x) e
    rw [map_mul, map_natCast, map_pow, map_sub, w007888.1, AlgHom.commutes] at e
    change algebraMap w340002 ℂ _ ∈ V
    rw [map_div₀, map_pow, map_sub, map_natCast, show algebraMap w340002 ℂ (v728589 σ c) = σ c from rfl, ← e,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 w113447.1.ne_zero)]
    exact m.w082776 (T.ev x : T.R →+* ℂ) V (m.w321603 pt.1) (m.w708764.1 hg).2
  have w685942 := fun b => (w318025 D C s K T o m ε W ψ l H N t V i n b).2.2 M B lv L
  obtain ⟨j, f, hf, d, e⟩ := (w685942 b).1 hb
  have d' := w007888.2.1 j f d
  obtain ⟨b', e'⟩ := w854316 ψ ((w292884 t).1 n) d'
  have w517423 : w143928 (3 * M) := ⟨Nat.mul_pos three_pos lv.1, dvd_mul_right _ _⟩
  obtain ⟨b', rfl⟩ := Ψ.surjective b'
  have w391106 := (act.lv _ w517423 b').2 ((act.lv _ w517423 b').1.1 (w086218 (dvd_mul_left _ _) ((w685942 _).2 ⟨j, _, (st f hf).1, d', e'⟩).1))
  obtain rfl : b = b' := by
    classical
    refine A.ext' (Finset.univ.image (W.f i)) fun y z z' h a a' => σ.injective ?_
    have k := w466273 A n a.1 fun l => (h _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))).elim fun _ r => r.1.v509008
    obtain ⟨y', w, mk', w364621⟩ := w178232 mk w517423.1 w517423.2 a.1
    obtain ⟨-, r, c, c0, hc⟩ := (C.ex 3 σ three_pos dvd_rfl w209388).2 _ _ _ mk' (C.wf _ _ _ _ mk').2.2.1
    obtain ⟨x₁, rfl⟩ := o.im.1.ge a.1
    obtain ⟨x₂, rfl⟩ := o.im.1.ge r
    obtain ⟨c₁, n₁, h₁⟩ := v957874 t x₁
    obtain ⟨c₂, n₂, h₂⟩ := v957874 t x₂
    have hz : ∀ k, T.ev (Units.mk0 _ (div_ne_zero ((map_ne_zero σ).2 n₁) (mul_ne_zero n₂ c0)) • x₂) (m.z k) = σ (T.ev x₁ (m.z k)) :=
      fun k => by rw [w395293, h₁, h₂, hc, map_mul, Units.val_mk0, Pi.smul_apply, smul_eq_mul]; field_simp
    replace k := (w581240 t x₁).2 k
    have := w122193 t d' e' ((hz _).trans_ne ((map_ne_zero σ).2 k))
    rw [mv x₁ _ w (by rwa [w640040, w640040, w782745]) (w917721 w364621 cg) hz f (m.w708764.1 hf).1, hz, w782745, ← map_pow, ← map_div₀,
      (w122193 t d e k).v584265 a] at this
    exact this.v584265 (w391106 _ _ _ _ mk' w364621 a')
  obtain ⟨k, g, hg, r, dg⟩ := w348610 w733006 w113447 (sub_mem (st _ hf).1 hf) (st _ hf).2
  refine ⟨k, (w685942 _).2 ⟨_, g, hg, dg j fun c x => by simp only [map_sub, d c x, d' c x, mul_sub], ?_⟩⟩
  simp only [map_div₀, map_pow, map_sub, map_natCast]
  rw [pow_mul, div_mul_eq_mul_div, ← mul_pow, sub_mul, e', e, ← map_sub, ← map_pow, ← r, map_mul, map_natCast,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 w113447.1.ne_zero)]
end

theorem w511031 (w282052 : w701186.w337583) (w050328 : w701186.w193571) (star : w701186.w907405) (w059037 : w701186.w992922) (w338389 : w701186.w270291) (w733006 : v169275.w211167) (w460962 : w243304.w828008) (w828527 : w243304.w481760)
    (w072722 : w243304.w909851) (off : w245507) (w318025 : w262357) (a1 : v191352) (a2 : v011509) (a3 : w800264) (w531508 : w771673) (w208129 : v132643.w329567) (S : w911996) (all : w588762 S) : w857780 S := by
  intro D 𝔱 T o m x w641148 is rat ε li N K₁ n0 fd
  obtain ⟨N₁, n1, w113447⟩ := w282052 T m o.can.1
  obtain ⟨N₂, w570428, w374330⟩ := w460962 D _ 3 T o m three_pos dvd_rfl is
  obtain ⟨N₃, w074350, al⟩ := all D D
  obtain ⟨N₄, w809400, up⟩ := w978769 m x
  obtain ⟨K₂, w240803, a2⟩ := a2 D _ T o m is
  obtain ⟨K₃, w091916, w249014⟩ := w828527 D (S.C D) _ 3 (w072722 D _ 𝔱 w641148).1 three_pos dvd_rfl
  obtain ⟨ζ, az, w338389⟩ := w338389 T D D o 1 _ m ⟨1, w150567⟩ is
  obtain ⟨w241775, w774419, w574720, w023185⟩ : ∃ w241775 : w559729, FiniteDimensional ℚ w241775 ∧ ζ ∈ w241775 ∧ m.v542217 w241775 x :=
    ⟨.adjoin ℚ (insert ζ (.range fun k => T.ev x (m.z k))), IntermediateField.finiteDimensional_adjoin (by
      rintro _ (rfl | ⟨k, rfl⟩); exacts [az.isIntegral, mem_algebraicClosure_iff'.1 (rat k)]),
      IntermediateField.subset_adjoin _ _ (.inl rfl), fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨k, rfl⟩)⟩
  obtain ⟨s, l, H, μ, N₀, K, W, ψ, sh, w269440, le, t, un, w531508⟩ := w531508 T D o _ m is _ ε is li
    (N * (3 * Nat.card (GL (Fin D.n) (ZMod 3)) * (N₁ * N₂) * (N₃ * N₄))) (K₁ ⊔ K₂ ⊔ (K₃ ⊔ w241775))
    (by have := Nat.card_pos (α := GL (Fin D.n) (ZMod 3)); positivity) inferInstance
  simp only [sup_le_iff] at le
  obtain ⟨f1, f2, w207706, w816711, w337210, w182488, w544219, w075745⟩ := w531508 id
  obtain ⟨g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795, w762454, w154881, w265582⟩ := a1 D _ s K T o m ε W ψ l H N₀ t
  obtain ⟨h1, h2⟩ := a2 s K ε W ψ l H N₀ t le.1.2
  obtain ⟨h3, a3⟩ := a3 D _ s K T o m ε W ψ l H N₀ t f1 f2
  have A : W.w706838 H N₀ := ⟨f1, g1, g2, w731638, w969539, w120277, w393090, w002667, w817409, w029795, w762454, w154881, h1, h3, f2, w207706, h2, w816711, w337210, w182488, w544219, w075745⟩
  clear f1 f2 w207706 w816711 w337210 w182488 w544219 w075745 g1 g2 w731638 w969539 w120277 w393090 w002667 w817409 w029795 w762454 w154881 h1 h2 h3 w531508
  have b := w059037 T D D o 1 _ m ⟨1, w150567⟩ is
  have nd : ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → (¬ p ∣ 3 * Nat.card (GL (Fin D.n) (ZMod 3)) ∧ ¬ p ∣ N₁ ∧ ¬ p ∣ N₂) ∧ ¬ p ∣ N₃ ∧ ¬ p ∣ N₄ :=
    fun p hp n => by
      have := mt (fun h : p ∣ _ => (h.mul_left N).trans w269440) n
      rwa [hp.dvd_mul, hp.dvd_mul, hp.dvd_mul (m := N₁), hp.dvd_mul (m := N₃), not_or, not_or, not_or, not_or] at this
  have w166225 : ∀ d, 0 < d → w143928 (3 * d ^ 2) := fun d h => ⟨by positivity, dvd_mul_right _ _⟩
  refine ⟨s, l, H, μ, N₀, K, W, sh, (dvd_mul_right _ _).trans w269440, le.1.1, A, fun p hp n v d hd => ?_, w265582, fun p hp n v r m₀ δ w991681 => ?_⟩ <;>
    obtain ⟨⟨p0, p1, p2⟩, w042049, w182631⟩ := nd p hp n
  · obtain ⟨B, L, q, u⟩ := b.2.2.2.2 _ (w166225 d hd.1).1 (w166225 d hd.1).2
    exact ⟨a3 _ _ B (w166225 d hd.1) (w793839 hp v.lt n) L (w050328 T m _ p (w113447 p hp p1 _ v.lt) B q (u p hp ⟨(w166225 d hd.1).1, fun r a c =>
      (a.dvd_mul.1 c).elim (fun e => (Nat.prime_dvd_prime_iff_eq a Nat.prime_three).1 e ▸ p0) fun e => hd.2 r a (a.dvd_of_dvd_pow e)⟩)),
      w646014 A t w318025 fun g k => (w374330 p hp p2 _ v.lt v.lt (al p hp w042049 v).2.1 d (hp.coprime_iff_not_dvd.2 fun e =>
        hd.2 p hp e (dvd_mul_right _ _)).symm (.inl hd) g k g (Subgroup.mem_zpowers g)).1⟩
  have w682313 : ¬ p ∣ 3 := mt (·.mul_right _) p0
  have w915672 := (hp.coprime_iff_not_dvd.2 w682313).symm
  have w368920 : ∀ (M : ℕ) B, M.Coprime p → w701186.w816164 (D' := D) o 1 M B → m.v080436 B → m.w862183 v.V B := fun M B c L q =>
    w991681.w072863.w368920 M B c q.le fun g γ h e => (L g).2 ⟨γ, h, by simpa using e⟩
  have et' : ∀ M, w143928 M → M.Coprime p → W.w862183 v.V.toSubring M := fun M lv c =>
    let ⟨_, L, q, _⟩ := b.2.2.2.2 M lv.1 lv.2; a3 _ M _ lv (w793839 hp v.lt n) L (w368920 M _ c L q)
  have pr : ∀ a ∈ K, a ∈ v.V → ∃ z : ℤ, (a - z) / p ∈ v.V := fun a h k => (w351412 hp v.lt k (w991681.one a h k)).imp fun z =>
    un p hp n _ v.lt _ (sub_mem h (intCast_mem K z))
  refine ⟨⟨hp, fun h => (hp.dvd_mul.1 h).elim w682313 n, w991681.w729349.1, pr⟩, et', fun d c => ⟨et' _ (w166225 d (Nat.pos_of_ne_zero fun e =>
    hp.ne_one (by simpa [e] using c))) (w915672.mul_left (c.pow_left 2)), w646014 A t w318025 fun g => w991681.w072863.iso d g c⟩, w225675 A t w318025 w991681.w072863.w113447,
    (al p hp w042049 v).2.1, w222038 t w059037 w318025 A v, w265926 t w059037 w318025 A w208129 w991681.w072863.w113447 (up p hp w182631 _ v.lt) w368920, fun σ M i lv c => ?_,
    fun σ d α β y y' u u' _ => off D _ p v σ d α β y y' _ _ u u' w991681.w729349.1, fun b _ => v163401 w991681.w729349.2 b⟩
  have := A.fin.1
  have fx := w307835 hp.ne_zero w991681.w729349.1 pr i
  obtain ⟨w209388, ⟨u, mk⟩, -⟩ := w249014 σ fun a h => fx a (le.2.1 h)
  obtain ⟨_, _, _, _, ⟨⟨pt, -⟩, -⟩, -⟩ := w991681.w072863.w059037
  have cg : ∀ M : ℕ, M.Coprime p → w217210 M (u M) 1 := fun M c => ((w991681.w883369.w719260 M 0 c).2.1 w340002 σ _ u (fun i i' => by
    simpa only [w640040] using mem_algebraicClosure_iff.2 (((b.2.1 x).2.1 rat).2 i i'))
      (fun a h k => i a h (isIntegral_trans a k.isIntegral).isAlgebraic) (w642268 t w059037 pt) mk).1
  obtain ⟨B, L, q, -⟩ := b.2.2.2.2 M lv.1 lv.2
  obtain ⟨Φ, w007888, w001209, co, mv⟩ := w338389 σ _ _ u M B (fx _ (le.2.2 w574720)) mk lv.1 L q (cg _ (w915672.mul_left c))
  exact ⟨_, _, u, mk, cg M c, fun Ψ act _ _ => w711549 A t w318025 w733006 w991681.w072863.w113447 lv L q w209388 mk (cg _ (w915672.mul_left c)) w007888 mv (fun f h =>
    (star T m _ p w991681.w072863.w113447 B σ Φ x q (w368920 M B c L q) w007888 (fun a k h => i a h k) w001209 co pt rat (mv x x u (by rwa [w640040])
      (cg _ (w915672.mul_left c)) fun k => (fx _ (le.2.2 (w023185 k))).symm) f h).imp_right And.left) pt act⟩

end w581521.w167885.w803503
