import P.M04922
import P.M39390
import P.M07028
import P.M42450
import P.M18775
import P.M38006
set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w837530.w964983
open w581521 w175273 w175273.w892357 MvPolynomial w399838.K w399838.U.w313887 Set w678882
open w399838 (w524132 A w265480 w733626 v023688 w671894 w547025 w224615)
open w299695 (Le E w938564)
open w810138 (w478944)
open w810138.F (w357546)
open w056784 (w294455 v996760)

theorem w458657 (w296653 : w879633) {κ₁ κ₂ μ₁ μ₂ ν₁ ν₂ : Type} [Fintype κ₁] [Fintype κ₂] [Fintype μ₁] [Fintype μ₂] [Fintype ν₁] [Fintype ν₂] {j R : ℕ} (b : w524132 R)
    (l : j ≤ R) (c₁ : Fintype.card κ₁ ≤ R) (c₂ : Fintype.card κ₂ ≤ R) (m₁ : Fintype.card μ₁ ≤ R) (m₂ : Fintype.card μ₂ ≤ R)
    (n₁ : Fintype.card ν₁ ≤ R) (n₂ : Fintype.card ν₂ ≤ R) {C₁ : (μ₁ × μ₂ → ℂ) → Prop} {C₂ : (ν₁ × ν₂ → ℂ) → Prop}
    {G : Fin j → (ν₂ → ℂ) × (κ₂ → ℂ) → Prop} (d₁ : w671894 R C₁) (d₂ : w671894 R C₂) (g : ∀ i, w671894 R (G i)) (ι : κ₁ → μ₁) (π : Fin j → ν₁ → μ₁) :
    w671894 (A 45 R) fun p : ((Fin j → κ₁ × κ₂) → ℂ) × (ν₁ × ν₂ → ℂ) => C₂ p.2 ∧ ∃ (x : Fin j → μ₁ → ℂ) (v' : Fin j → μ₂ → ℂ) (v : Fin j → κ₂ → ℂ)
      (y : ν₂ → ℂ) (s : ℂ), ¬s = 0 ∧ (∀ i, C₁ (fun k => x i k.1 * v' i k.2) ∧ G i (y, v i)) ∧
        (∀ c, p.1 c = s * ∏ i, x i (ι (c i).1) * v i (c i).2) ∧ ∀ k, p.2 k = (∏ i, x i (π i k.1)) * y k.2 := by
  have := w126738.w975141 w296653 b
  have : w219439 (w975141 b) j 0 := ⟨l⟩
  have : w219439 (w975141 b) (Fintype.card κ₁) 0 := ⟨c₁⟩
  have : w219439 (w975141 b) (Fintype.card κ₂) 0 := ⟨c₂⟩
  have : w219439 (w975141 b) (Fintype.card μ₁) 0 := ⟨m₁⟩
  have : w219439 (w975141 b) (Fintype.card μ₂) 0 := ⟨m₂⟩
  have : w219439 (w975141 b) (Fintype.card ν₁) 0 := ⟨n₁⟩
  have : w219439 (w975141 b) (Fintype.card ν₂) 0 := ⟨n₂⟩
  have := (w673381.v376620 (s := w975141 b) d₁).comp
  have := (w673381.v376620 (s := w975141 b) d₂).comp
  have := fun i => (w673381.v376620 (s := w975141 b) (g i)).comp
  exact w946645 (w975141 b) 45
def w820545 : Prop := ∀ M, 0 < M → 3 ∣ M → ∀ (D E : w063846) j (e : Fin j × Fin D.n ≃ Fin E.n), w399838.U.w353565 e → ∀ p q,
  w399838.U.w283160 e q ∈ w581521.w059429 (E.w499190 M) {w399838.U.w283160 e p} → ∀ i, q i ∈ w581521.w059429 (D.w499190 M) {p i}
theorem w349351 {g r M R : ℕ} (b : w524132 R) (l : g + r ≤ R) (m : M ≤ R) : Fintype.card (w228282.w247873 g r M) ≤ E 1 R := w938564 b (by
  have r' : ∀ {j}, Le j R r := Le.v570375 (by omega)
  have g' : ∀ {j}, Le j R g := Le.v570375 (by omega)
  refine Le.v558824 (b := (r * r + 1) * M ^ (g + g)) ?_ (((r'.mul r').add Le.v952775).mul ((Le.v570375 m).pow (g'.add g')))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans_eq (by simp))) (by simp))
variable {F : ℕ → ℕ} {S : w911996} {g r M R m n k : ℕ}
theorem w774495 (γ : w265480 F) (b : w524132 R) (m : ℕ) : w524132 (F^[m] R) := b.trans (w805401 (m := 0) γ (Nat.zero_le m) R)
theorem v512875 {x : ℕ} (γ : w265480 F) (b : w524132 R) (m : ℕ) (h : Le 99 (F^[m] R) x) : x ≤ F^[m + 1] R := (w938564 (w774495 γ b m) h).trans (w029068 γ (w774495 γ b m) le_rfl)
theorem w537118 {x : ℕ} (γ : w265480 F) (n : ℕ) (h : x ≤ F^[m] R) (l : k ≤ 9 * n := by omega) : A k x ≤ F^[n + m] R :=
  (w349825 γ l x).trans ((γ.mono.iterate n h).trans_eq (Function.iterate_add_apply F n m R).symm)
theorem w038708 {D : w063846} (d : m ∣ n) : D.w499190 n ≤ D.w499190 m :=
  Subgroup.closure_mono fun _ h => And.intro h.1 fun a c => (Int.natCast_dvd_natCast.2 d).trans (h.2 a c)
theorem w038555 (h : w056784.v080436 9 g M) : w056784.v080436 7 g M := ⟨h.1, (Nat.factorial_dvd_factorial (w299695.w848451 (by omega) _)).trans h.2⟩
theorem w043570 (h : w056784.v080436 9 g M) : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (w299695.w633640 9 _))).trans h.2
theorem w145038 (a : w481439) (lm : w860035) (fa : w999565 F S) (h : w056784.v080436 9 g M) (r : ℕ) (B : w892357 g) : w779333 B r M ((S.C B.D).θ M) ∧
    ∃ (𝒟 : w228282.v974137 g r M ⊥) (ε : Fin 𝒟.n ≃ w228282.w247873 g r M) (f : w417289 S ⟨r, ⊥, 𝒟, B⟩), (∀ T i, 𝒟.θ T i = w228282.co M T (ε i)) ∧
      ∀ Q R, w524132 Q → g + r ≤ Q → M ≤ Q → E 95 Q ≤ R → w753068 B R → w863139 ⟨r, ⊥, 𝒟, B⟩ R ∧ w915899 f.v657442 (F R) := by
  have l := lm g M (w038555 h) r B _ _ _ ((S.C B.D).base M h.1 (w043570 h)).1
  obtain ⟨c, w085098, w113447⟩ := l.w499190.2.2.1
  obtain ⟨⟨w111452, w457948⟩, -⟩ := a.b.w409611 _ r _ c w085098 w113447
  obtain ⟨𝒟, ε, d, q⟩ := w056784.v542856.w775107 a.l.w556812 (a.b.w860498 _ _ _ c w085098 w113447) w457948
  obtain ⟨f, k⟩ := fa g M h ⟨r, ⊥, 𝒟, B⟩
  refine ⟨l, 𝒟, ε, f, q, fun Q R b u v w s => (and_iff_left_of_imp (k R)).2 ⟨⟨⟨(w299695.w689939 95 v).trans w, u.trans ((w299695.w633640 95 Q).trans w)⟩,
    ((Fintype.card_fin _).symm.trans (Fintype.card_congr ε)).trans_le ((w299695.up (w349351 b u v)).trans w), fun i => (d i).trans_le (w399838.K.P.v224196 s.1.1), bot_le⟩, s⟩⟩
attribute [local irreducible] w399838.A w299695.E
variable (a : w481439) (fx : w299695.w409063) (p1 : w810138.w250134.w047994) (w296653 : w879633) (w001567 : w660895) (w085240 : w061500) (w397363 : w663842) (w857491 : w399838.U.w101355) (sl : w820545) (bL : w228282.w018871.w384032)
  (lm : w860035) (w322294 : w895279) (w731930 : w329198) (x : w028937 F S) (fa : w999565 F S) (zp : w133879 F S)
include a fx p1 w296653 w001567 w085240 w397363 w857491 sl bL lm w322294 w731930 x fa zp
theorem pow {B : w892357 g} (lv : w056784.v080436 9 g M) {Q j : ℕ} (u : g + r ≤ Q) (v : M ≤ Q) (s : w753068 B Q) (l : j ≤ Q) : ∃ w203621 w609610,
    w353565 (B.X r) (w228768 (w228282.co M) ((S.C B.D).θ M)) (w060384 M ⊥) (w930344 M ⊥) j ((g + r) ^ 2 + B.E.n) w203621 w609610 ∧ ∀ R ≤ Q, ∀ 𝒢, w294455 R 𝒢 →
      w923175 (w589179.w043532 j (B.X r)) (w589179.w857491 (w228768 (w228282.co M) ((S.C B.D).θ M))) w203621 (F^[30] Q)
        (v996760 (w589179.w043532 j (B.X r)) (w589179.w857491 (w228768 (w228282.co M) ((S.C B.D).θ M))) 𝒢 (0 : Fin 0 → ℂ)) := by
  have γ := x.w779923.tow265480
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] Q ≤ F^[n] Q := fun h => w805401 γ h Q
  have w087246 : Q * Q + 65536 ≤ F^[1] Q := v512875 γ b 0 (((Le.v570375 le_rfl).mul (Le.v570375 le_rfl)).add Le.v952775)
  have w105579 : g * j + r * j ≤ Q * Q := (add_mul _ _ _).ge.trans (Nat.mul_le_mul u l)
  obtain ⟨D', e, p, w392112⟩ := w857491 B.D j
  obtain ⟨B', rfl, s'⟩ := x.w678970 (g * j) D' (Q * Q) (by omega) (w392112 Q s.1 l)
  obtain ⟨M', d, w517423, v'⟩ : ∃ M', M ∣ M' ∧ w056784.v080436 9 (g * j) M' ∧ M' ≤ F^[3] Q := ⟨_, dvd_mul_right M _, ⟨Nat.mul_pos lv.1 (Nat.factorial_pos _),
    dvd_mul_left _ _⟩, v512875 γ b 2 ((Le.v570375 (v.trans (up (m := 0) (by omega)))).mul (Le.v570375 (w029068 (m := 1) γ le_add_self (by omega))).v576702)⟩
  obtain ⟨h, -⟩ := w145038 a lm fa lv r B
  obtain ⟨-, w056375, ε₁, f₁, e₁, k₁⟩ := w145038 a lm fa ⟨w517423.1, lv.2.trans d⟩ r B
  obtain ⟨h', 𝒟, ε, f, e₂, k₂⟩ := w145038 a lm fa w517423 (r * j) B'
  have w : E 95 (F^[3] Q) ≤ F^[4] Q := w029068 γ (w774495 γ b 3) le_rfl
  replace s' := w128656 s' ((w922984 (m := 1) γ (by omega)).trans (up (n := 4) (by omega)))
  replace s := w128656 s (up (m := 0) (n := 4) (by omega))
  obtain ⟨t₁, -, -, -, c₁⟩ := k₁ _ _ (w774495 γ b 3) (u.trans (up (m := 0) (by omega))) v' w s
  obtain ⟨t₂, n₂, -, -, c₂⟩ := k₂ _ _ (w774495 γ b 3) ((w105579.trans (le_self_add.trans w087246)).trans (up (by omega))) v' w s'
  have L : w399838.v080436 M (F^[4] Q) := ⟨lv.1, w043570 lv, v.trans (up (m := 0) (by omega))⟩
  have L' : w399838.v080436 M' (F^[4] Q) := ⟨w517423.1, w043570 w517423, v'.trans (up (by omega))⟩
  have w760360 : F (F^[4] Q) = F^[5] Q := (Function.iterate_succ_apply' F 4 Q).symm
  have G := fun i => x.nm.w779923 _ _ (v424999 e i) 0 M' M _ s'.1 s.1 L' L (fun a k => w037932 s.1.1 (by
    simp only [v424999, Matrix.of_apply]; split_ifs <;> simp)) (fun _ => w037932 s.1.1 (mul_zero (0 : ℝ))) (w975375 p i).1
  simp only [(w975375 p _).2] at G
  have w047157 := (x.nm.nm _ M _ s.1 L).r
  have r2 := (x.nm.nm _ M' _ s.1 L').r
  have w080042 := (x.nm.nm _ M' _ s'.1 L').r
  rw [w760360] at c₁ c₂ n₂ G w047157 r2 w080042
  obtain ⟨π, hπ⟩ := (bL g r j M').1
  obtain ⟨ι, hι⟩ := (bL g r j M).2 M' w517423.1 d
  have w433707 := ((w349351 b u v).trans (w029068 (m := 0) γ b le_rfl)).trans (up (n := 5) (by omega))
  have w542547 := l.trans (up (m := 0) (n := 5) (by omega))
  have w249014 : ∀ {n c}, n ≤ c → Fintype.card (Fin n) ≤ c := (Fintype.card_fin _).trans_le
  have w841755 : ∀ z ∈ w589179.w043532 j (B.X r), w283160 e z ∈ B'.X (r * j) := fun z m => ⟨(hπ _ fun i => (m i trivial).1).1, (p.2.1 _).2 fun i => (m i trivial).2⟩
  have gp : w671894 (F^[10] Q) (w547025 (w589179.w043532 j (B.X r)) (w589179.w857491 (w228768 (w228282.co M) ((S.C B.D).θ M))) fun z => f.v657442.θ (w283160 e z)) := by
    refine w399838.K.P.w377051 ((congrArg (w671894 _) (funext fun z => propext ⟨?_, ?_⟩)).mpr (w458657 w296653 (w774495 γ b 5) w542547 w433707 (w249014 w047157) (w249014 (t₁.1.2.1.trans (up (by omega))))
      (w249014 r2) (w249014 (t₂.1.2.1.trans (up (by omega)))) (w249014 w080042) c₁ c₂ G (ε₁.symm ∘ ι) fun i => ε₁.symm ∘ π i ∘ ε)) (w537118 γ 5 le_rfl)
    · rintro ⟨z, m, t, t', t0, t1, rfl⟩
      refine ⟨⟨_, w841755 z m, t', t1, rfl⟩, fun i => w056375.θ (z i).1, fun i => (S.C B.D).θ M' (z i).2, fun i => (S.C B.D).θ M (z i).2,
        t' • (S.C B'.D).θ M' (w283160 e z).2, t, t0, fun i => ⟨⟨z i, m i trivial, 1, one_ne_zero, (one_smul _ _).symm⟩, _, (w841755 z m).2, t', 1, t1,
          one_ne_zero, Prod.ext rfl ((congrArg _ (w585753 (fun i => (z i).2) i).symm).trans (one_smul _ _).symm)⟩, fun c => ?_, fun k => ?_⟩
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← hι]; rfl
      · simp only [e₁, Function.comp, Equiv.apply_symm_apply, ← (hπ _ fun i => (m i trivial).1).2, ← e₂]
        exact mul_left_comm _ _ _
    rintro ⟨⟨z₀, m₀, w737203⟩, X, V', V, y, t, t0, o, w802905, w538570⟩
    rw [funext w538570] at w737203
    obtain ⟨τ, w416359, rfl⟩ := (v385814 (a := 𝒟.θ z₀.1) (b := (S.C B'.D).θ M' z₀.2) (x := fun k => ∏ i, X i (ε₁.symm (π i (ε k)))) (y := y) w737203 (f.model.ne z₀ m₀)).2
    choose T m₁ o₁ using fun i => (o i).1
    choose α α0 hα using fun i => (v385814 (a := w056375.θ (T i).1) (b := (S.C B.D).θ M' (T i).2) (x := X i) (y := V' i) (o₁ i) (f₁.model.ne _ (m₁ i))).1
    choose Y m σ σ' w118748 σ1 q using fun i => (o i).2
    have w351761 : ∀ z ∈ B'.D.X, ∀ i, (fun a => z (e (i, a))) ∈ B.D.X := fun z m => (p.2.1 _).1 ((w592657 z).symm ▸ m)
    choose β w564077 hβ using fun i => show w478944 ((S.C B.D).θ M fun a => z₀.2 (e (i, a))) ((S.C B.D).θ M fun a => Y i (e (i, a))) from
      let ⟨γ, g, k⟩ := (((S.C B'.D).base M' L'.1 L'.2.1).1.sep _ m₀.2 _ (m i)).1 ⟨(σ i)⁻¹ * τ, mul_ne_zero (inv_ne_zero (w118748 i)) w416359, by
        rw [mul_smul, eq_inv_smul_iff₀ (w118748 i)]; exact (congrArg Prod.fst (q i) :).symm⟩
      let ⟨δ, c, _, w, z⟩ := sl M L.1 L.2.1 _ _ j e p _ _ ⟨γ, w038708 d g,
        _, (w592657 _).symm, (w592657 _).trans k⟩ i
      (((S.C B.D).base M L.1 L.2.1).1.sep _ (w351761 _ m₀.2 i) _ (w351761 _ (m i) i)).2 ⟨δ, c, w ▸ z⟩
    refine ⟨fun i => ((T i).1, fun a => z₀.2 (e (i, a))), fun i _ => ⟨(m₁ i).1, w351761 _ m₀.2 i⟩, t * ∏ i, α i * (σ' i * β i), (∏ i, α i) * τ,
      mul_ne_zero t0 (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (α0 i) (mul_ne_zero (σ1 i) (w564077 i))),
      mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => α0 i) w416359, Prod.ext (funext fun c => (w802905 c).trans ?_) (funext fun k => (w538570 k).trans ?_)⟩
    · show _ = _ * ∏ i, w228282.co M (T i).1 (c i).1 * (S.C B.D).θ M (fun a => z₀.2 (e (i, a))) (c i).2
      rw [mul_assoc, ← Finset.prod_mul_distrib]
      refine congrArg (t * ·) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα, show V i = σ' i • (S.C B.D).θ M fun a => Y i (e (i, a)) from congrArg Prod.snd (q i), hβ, hι]
      simp only [e₁, Function.comp, Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · show _ = _ * (𝒟.θ (w228282.w018871.w283160 j fun i => (T i).1) k.1 * (S.C B'.D).θ M' (w399838.U.w283160 e fun i a => z₀.2 (e (i, a))) k.2)
      rw [w592657, e₂, (hπ _ fun i => (m₁ i).1).2, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
      refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
      rw [hα]
      exact congrArg (α i * ·) ((e₁ _ _).trans (congrArg _ (ε₁.apply_symm_apply _)))
  have w221971 : ∀ z k, f.v657442.θ z k = w228768 (w228282.co M') ((S.C B'.D).θ M') z (ε k.1, k.2) := fun x i => congrArg (· * (S.C B'.D).θ M' x.2 i.2) (e₂ x.1 i.1)
  have w621253 : w357546 (w228768 (w228282.co M') ((S.C B'.D).θ M')) = w357546 f.v657442.θ :=
    (w228282.w018871.w122194 (ε.prodCongr (.refl _)) w221971 _).symm
  have n₁ : Fintype.card (Fin j → w228282.w247873 g r M × Fin ((S.C B.D).r M)) ≤ F^[6] Q := v512875 γ b 5 (by
    rw [Fintype.card_fun, Fintype.card_prod]; exact ((Le.v570375 w433707).mul (Le.v570375 (w249014 w047157))).pow (Le.v570375 (w249014 w542547)))
  obtain ⟨𝒯, w097175⟩ := h.mod
  obtain ⟨w942810, w353001⟩ := w589179.w898034 w097175 j
  obtain ⟨x1, w838305⟩ := w322294 g r j B B' e p M _ _ _ _ _ d h h'
  refine ⟨_, _, x1, fun R lR 𝒢 i => ?_⟩
  have cl := (w731930 g r j B B' e p M _ _ _ _ _ d h h').1 _ (w475768 i)
  replace w838305 := fun W => w838305 _ W (w475768 i)
  obtain ⟨U, u1, w780697⟩ := w060677 (X := w589179.w043532 j (B.X r)) (θ := w589179.w857491 (w228768 (w228282.co M) ((S.C B.D).θ M))) p1 i
    ((v512875 γ b 0 (Le.pow Le.v952775 (Le.v570375 lR))).trans (up (n := 10) (by omega)))
  rw [w621253] at cl w838305
  have w785338 : ∀ {κ} (v : κ → ℂ), w478944 v v := fun v => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨𝒢', c, g1, ⟨K, w086941, c', g2, w731638, w969539⟩, w120277⟩ := w886839 w296653 (w774495 γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) w001567 gp w085240 w397363 u1 cl
    (fun w m => by
      obtain ⟨γ, a, δ, c, _, ⟨z, n, rfl⟩, o⟩ := id m
      obtain ⟨t, t0, o'⟩ := (h'.sep _ (w841755 z n.1) w (cl.elim fun _ u => (u.2.le m).1)).2 ⟨γ, a, δ, c, _, rfl, o⟩
      exact ⟨z, w780697 ▸ n, t, t0, _root_.funext fun k => (w221971 w k).trans ((congrFun o' (ε k.1, k.2)).trans
        (congrArg (t * ·) (w221971 _ k).symm))⟩)
    fun z n => ⟨_, let ⟨γ, a, δ, c, _, w, o⟩ := (h'.sep _ (w841755 z n.1) _ (w841755 z n.1)).1 (w785338 _); ⟨γ, a, δ, c, _, ⟨z, w780697.ge n, w.symm⟩, o⟩, rfl⟩
  have w269045 : A 20 (F^[10] Q) ≤ F^[13] Q := w537118 γ 3 le_rfl
  obtain ⟨ω, w247127, w187560, w850106, w392929⟩ := zp _ M' w517423 _ f _ (w262448 t₂ ((up (n := 10) (by omega)).trans (w399838.w060607.w214441 20 _))) 1
    (w399838.K.P.v224196 ((w774495 γ b 10).trans (w399838.w060607.w214441 20 _))) 𝒢' g1 c _ _ ⟨K, w086941, c', g2, w731638, w969539⟩
  have w741384 : ∀ {j}, Le j (F^[14] Q) (A 19 (F^[10] Q)) := Le.v570375 (w537118 γ 4 le_rfl)
  replace w247127 : ω ≤ F^[15] Q := le_trans (by exact_mod_cast w247127) (v512875 γ b 14 (((w741384.add w741384).add (Le.v952775 (a := 2))).pow (Le.v570375 (w922984 γ w269045))))
  rw [w120277] at w838305
  have w582664 : {W | _} ⊆ w807418 e M '' {W | _} := fun W o => (w838305 W o).imp fun _ v => ⟨v.1, v.2.symm⟩
  refine ⟨(w187560.image _).subset w582664, (((ncard_le_ncard w582664 (w187560.image _)).trans (ncard_image_le w187560)).trans w850106).trans (w247127.trans (up (by omega))), fun W o => ?_⟩
  obtain ⟨W', o', rfl⟩ := w838305 W o
  have N : ∀ {j}, Le j (F^[15] Q) (Fintype.card f.v657442.κ) := Le.v570375 (n₂.trans (up (by omega)))
  obtain ⟨Z, w617143, w020316⟩ := w056784.A.w145985 fx f.model o'.1 ((v512875 γ b 5 ((Le.v570375 n₂).add Le.v952775)).trans (up (n := 15) (by omega))) (w056784.A.w992178.mono (w392929 W' o').1 w247127)
  obtain ⟨ω', dg⟩ := w866782 fx w353001 o.1
  refine w056784.A.w992178.mono (w877883 (V := {z ∈ w589179.w043532 j (B.X r) | w283160 e z ∈ W'}) (W := w807418 e M W') w296653 (w774495 γ b 16) (n₂.trans (up (by omega))) (n₁.trans (up (by omega))) w001567
    (w399838.K.P.w377051 (w703673 (w774495 γ b 10) (n₁.trans (up (by omega))) (n₂.trans (up (by omega))) gp) (w537118 γ 6 le_rfl))
    ⟨Z, fun P m => w724932 (w617143 P m) (v512875 γ b 15 ((Le.v570375 le_rfl).pow ((Le.pow Le.v952775 ((N.add Le.v952775).mul (N.add Le.v952775))).mul
      ((N.add Le.v952775).pow Le.v952775)))), Set.ext fun z => and_congr_right fun m => (Set.ext_iff.1 w020316 _).trans (and_iff_right (w841755 z m))⟩
    (fun z m => ⟨z, fun i => ⟨m.1 i trivial, (h.sep _ (m.1 i trivial) _ (m.1 i trivial)).1 (w785338 _)⟩, m.2⟩) (fun q m => ?_) dg) (w537118 γ 13 (w537118 γ 1 le_rfl))
  obtain ⟨z, m1, w066881⟩ := id m
  exact ⟨z, ⟨fun i _ => (m1 i).1, w066881⟩, w399838.U.w542701.v477196 fun i => (h.sep _ (m1 i).1 _ ((o.2.1 m).1 i trivial)).2 (m1 i).2⟩

theorem w740539 (y : w037870) (t : w432984) (l1 : w436873) (w983981 : w369628) : w211209 (v023688 (w733626 F)) S := fun g r M R B lv w785716 s δ V w246706 => by
  have γ := x.w779923.tow265480
  have b := s.1.1
  have up : ∀ {m n}, m ≤ n → F^[m] R ≤ F^[n] R := fun h => w805401 γ h R
  have v := (w299695.w633640 95 M).trans w785716.1
  obtain ⟨h, 𝒟, ε, f, e, k⟩ := w145038 a lm fa lv r B
  obtain ⟨-, n, -, -, c⟩ := k R _ b w785716.2 v (w029068 (m := 0) γ b le_rfl) (w128656 s (up (m := 0) (by omega)))
  rw [← Function.iterate_succ_apply' F] at n c
  have n' := (Fintype.card_congr (ε.prodCongr (.refl _))).ge.trans n
  obtain ⟨𝒯, w097175⟩ := h.mod
  obtain ⟨ω, d⟩ := w866782 fx w097175 (top a t l1 h)
  replace d := w056784.A.w992178.mono (w877883 w296653 (w774495 γ b 3) (n'.trans (up (by omega))) (n'.trans (up (by omega))) w001567 (w399838.K.P.w377051 (self w296653 (w774495 γ b _) n' n
    (ε.prodCongr (.refl _)) (fun x i => congrArg (· * (S.C B.D).θ M x.2 i.2) (e x.1 i.1)) c) (w537118 γ 1 le_rfl)) ⟨∅, fun _ => False.elim,
      Set.ext fun _ => (and_iff_left fun _ => False.elim).symm⟩ Subset.rfl
    (fun q m => ⟨q, m, 1, one_ne_zero, (one_smul _ _).symm⟩) d) (w537118 γ 3 (w537118 γ 1 le_rfl))
  have w810668 := (v512875 γ b 0 (((Le.v570375 w785716.2).pow (Le.v952775 (a := 2))).add (Le.v570375 s.2.2.1.2.1.1))).trans (up (n := 3 + (1 + 3)) (by omega))
  have w583709 := n'.trans (up (n := 3 + (1 + 3)) (by omega))
  have w747348 := w774495 γ b (3 + (1 + 3))
  have w277002 := up (m := 0) (n := 3 + (1 + 3)) (by omega)
  have w623347 : F^[3 + (1 + 3)] R ≤ F^[7] (δ + R) := γ.mono.iterate 7 le_add_self
  generalize F^[3 + (1 + 3)] R = β at *
  have c1 : Monotone fun d => F^[30] (d + R) := fun _ _ l => γ.mono.iterate 30 (Nat.add_le_add_right l R)
  have am : ∀ k, Monotone (A k) := by unfold A; exact (ack_mono_right 6).iterate
  have w085608 : ∀ x, A 1 x ≤ A 3 (F^[30] (A 3 (x + β) + R) + x + β) := fun x => (w599283 (by decide) x).trans (am 3 (le_add_self.trans le_self_add))
  refine w059348 (w730706 fx _ _ _ _ 𝒯 _ β _ w097175 (top a t l1 h) w747348 w583709 d (fun x z l => am 3 (Nat.add_le_add_right (Nat.add_le_add (c1 (am 3
    (Nat.add_le_add_right l β))) l) β)) w085608 (w983981 _ _ _ _ 𝒯 _ _ β _ w097175 (w118534 a t l1 h) (w311513 a y t l1 h)
      (fun Z ⟨l, x, n, e⟩ => ⟨l, x, (((l1 g r B).2 l x).1 n).1, e⟩) w747348 w583709 c1 fun R' j l => ?_) δ V w246706) ?_
  · obtain ⟨S', s', k, k'⟩ := pow a fx p1 w296653 w001567 w085240 w397363 w857491 sl bL lm w322294 w731930 x fa zp (Q := R' + R) lv (w785716.2.trans le_add_self) (v.trans le_add_self)
      (w128656 s le_add_self) (l.trans le_self_add)
    exact ⟨S', s', ⟨k.sub, k.w361913, fun Y Z p w674330 w399631 T w514551 w532452 => (k.up Y Z p w674330 w399631 T w514551 w532452).imp fun _ v =>
      ⟨v.1, v.2.trans (add_le_add (Nat.cast_le.2 w810668) le_rfl)⟩, k.low⟩, k' R' le_self_add⟩
  have f1 : ∀ x, β ≤ x → A 3 (F^[30] (A 3 (x + β) + R) + x + β) ≤ F^[35] x := fun x l => by
    have w279451 := w747348.trans l
    have u : ∀ {j} m {z}, z ≤ x → Le j (F^[m] x) z := fun m _ h => Le.v570375 (h.trans (w805401 (m := 0) γ (Nat.zero_le m) x))
    exact w537118 γ 1 (v512875 γ w279451 (30 + 3) (((Le.v570375 ((γ.mono.iterate 30 (v512875 γ w279451 2 ((Le.v570375 (w537118 γ 1 (v512875 γ w279451 0 ((u 0 le_rfl).add (u 0 l))))).add
      (u 2 (w277002.trans l))))).trans_eq (Function.iterate_add_apply F 30 3 x).symm)).add (u _ le_rfl)).add (u _ l)))
  generalize hf : (fun x => A 3 (F^[30] (A 3 (x + β) + R) + x + β)) = φ
  have f2 : ∀ n x, β ≤ x → φ^[n] x ≤ F^[35 * n] x := fun n => by
    induction n with
    | zero => exact fun _ _ => le_rfl
    | succ n ih => exact fun x l => (ih _ (hf ▸ l.trans ((w399838.w060607.w214441 1 x).trans (w085608 x)))).trans (((γ.mono.iterate _ (hf ▸ f1 x l))).trans_eq
        (Function.iterate_add_apply F (35 * n) 35 x).symm)
  have w279451 : w524132 (δ + R) := b.trans le_add_self
  have w617143 := v512875 γ w279451 7 ((Le.v570375 (le_self_add.trans (w805401 (m := 0) γ (Nat.zero_le 7) _))).add (Le.v570375 w623347))
  have w020316 := (v512875 γ w279451 7 ((Le.v570375 w623347).add (Le.v570375 w623347))).trans (w805401 (n := 99) γ (by omega) _)
  refine (f2 _ _ le_add_self).trans (((γ.mono.iterate _ w617143).trans_eq (Function.iterate_add_apply F _ _ _).symm).trans ((w805401 γ
    (n := 99 * F^[99] (δ + R)) (by unfold w524132 at w747348; omega) _).trans_eq (congrFun (Function.iterate_mul F 99 _) _)))
omit a fx p1 w296653 w001567 w085240 w397363 w857491 sl bL lm w322294 w731930 x fa zp
theorem w979631 (ch : N.w722121) (cn : w581521.w964983.w731612) (lv : w581521.F.w249175) (base : w006228) (w095070 : w288750) (dq : w810138.w527224.w721935) (S : w911996) : w820545 := fun _ m0 w894543 D _ _ _ h p q =>
  ((w399838.U.w542701.w938053 ch cn lv w894543 base w095070 dq m0 (S.C D) h).2.2.2 p q).1
end w837530.w964983
