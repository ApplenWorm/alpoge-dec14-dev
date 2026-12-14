import P.M19495

set_option autoImplicit false
noncomputable section
namespace w175273.J
open w581521 w175273.L w892357 w810138.F Matrix Metric MvPolynomial
open w810138 (w478944 w890648)
open w228282 (v482476 w419489 w143928.mono w143928.v873474 w145791)
open w228282.N (w368519 w418514 w203803 w011656)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r} {κ κ' S : Type} (a : w481439) (x₀ : w037870) (w749342 : w432984) (l1 : w436873) (h3 : 3 ∣ M)
include a x₀ w749342 l1 h3

theorem v892529 (w079641 : w968803) (w166225 : w093973) (w419095 : w228282.w642562.w886607 𝔲) {l : B.L r} {z : B.P r} (n : w496948 l z) (s : v460018 l z ⊆ v657442 M 𝔲 z) :
    v460018 l z ⊆ v460018 (w240665 𝔲 z) z := by
  obtain ⟨⟨Ω, Φ, c1, c2, w915672, -, w905775, w383179, -⟩, -⟩ := w079641 g r B l z n
  obtain ⟨n1, w570428, -⟩ := ((l1 g r B).2 _ _).2 n
  have := w038129 (B := B) (r := r)
  have t := fun (γ : w810138.w467740 (g + r) × w473129 B.D.n) (h : w419489 γ.1 ∧ γ.2 ∈ B.D.w499190 3) => w031880 w749342 l1 w419095 h.1 h.2 (w570428 n1)
  obtain ⟨_, ⟨γ, u, rfl⟩, v⟩ := w166225 g r B _ Ω Φ ((fun γ : w810138.w467740 (g + r) × w473129 B.D.n => v481252 γ.1 γ.2 '' v460018 (w240665 𝔲 z) z) ''
    {γ | w419489 γ.1 ∧ γ.2 ∈ B.D.w499190 3}) c1 (c2.isConnected ⟨0, w915672⟩) w383179 (w905775.le.trans w570428) ((Set.to_countable _).image _)
    (Set.forall_mem_image.2 fun γ u => ⟨_, _, (((l1 g r B).2 _ _).1 ((l1 g r B).1 𝔲 w419095 _ (t γ u).1).1).1, (t γ u).2.1⟩)
    ⟨0, w915672, Filter.eventually_of_mem (c1.mem_nhds w915672) fun w m => let ⟨γ, u, δ, v, p, o, e⟩ := s (w905775.le ⟨w, m, rfl⟩)
      ⟨_, ⟨(γ, δ), ⟨w228282.w822929 a.l u, w912113 x₀.lv _ h3 v⟩, rfl⟩, p, o, e.symm⟩⟩
  replace v := (w905775.ge.trans v).trans (t γ u).2.1.le
  exact v.trans (w118672 a l1 w419095 (t γ u).1 (v n1) (t γ u).2.2.le).le

theorem top [Fintype κ] {c₀ 𝒯} (hg : w228282.w767388 g M c₀ 𝒯) (D : w228282.v974137 g r M 𝔲) {θ : w295602 B.D.n ℝ → κ → ℂ} (n0 : ∀ y ∈ B.D.X, θ y ≠ 0)
    (M0 : 0 < M) {Θ : B.P r → κ' → ℂ} (w097175 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, w478944 (Θ x) (Θ z) ↔ z ∈ w059429 M (v460018 (v482476 g 𝔲, ⊥) x))
    (w398810 : ∀ p ∈ B.X r, dim (B.X r) (w357546 Θ) (v657442 M 𝔲 p) + Module.finrank ℚ 𝔲 = w457948 (w240665 𝔲 p) p)
    (cl : ∀ W, v556251 (B.X r) (w357546 Θ) W → v556251 (B.X r) (w357546 (w228768 (w228282.co M) θ)) W)
    (co : ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, w003027 (B.X r) (w357546 Θ) fun x z => x ∈ B.X r ∧ z = v481252 γ δ x)
    (ju : ∀ V (Z : w228282.w380327 g r M 𝔲) (x : ℂ → B.P r), v556251 (B.X r) (w357546 Θ) V → w676963 x → (x 0).1 ∈ Z.v129527 →
      (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) → (∀ l, w496948 l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ v460018 l (x 0)) →
        w890648 (1 + w457948 (l ⊓ w240665 𝔲 (x 0)) (x 0)) fun t => v811181 (x t)) → v383889 (B.X r) Θ (v657442 M 𝔲) V (x 0))
    {PP c} (red : ∀ z ∈ B.X r, ∃ γ, w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, w583508 PP c (v481252 γ δ z)) {Q : S → ℕ → B.P r → Prop}
    (hC : w153377 (w228768 (w228282.co M) θ) 𝔲 PP c Q) (e : ℕ) {V} (hV : v556251 (B.X r) (w357546 Θ) V) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ s (k N : ℕ) (Y : ℝ) (F : Finset (B.P r)), 1 ≤ Y → N ≤ Y → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (w357546 Θ) (v657442 M 𝔲 p) = k ∧
      ∀ z ∈ v460018 (v482476 g 𝔲, ⊥) p, ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, Q s ((N + 2) ^ (e + 1)) (v481252 γ δ z)) →
      (∀ p ∈ F, ∀ q ∈ F, w478944 (Θ p) (Θ q) → p = q) → C * Y ^ ε < F.card → ∃ p ∈ F, v383889 (B.X r) Θ (v657442 M 𝔲) V p := by
  classical
  have w841755 := a.b.w860498 g r M c₀ 𝒯 hg
  have tr : ∀ γ, w419489 γ → ∀ δ ∈ B.D.w499190 3, ∀ W, v556251 (B.X r) (w357546 Θ) W → v556251 (B.X r) (w357546 Θ) (v481252 γ δ '' W) ∧
      (w989219 (B.X r) (w357546 Θ) W → w989219 (B.X r) (w357546 Θ) (v481252 γ δ '' W)) ∧
        dim (B.X r) (w357546 Θ) (v481252 γ δ '' W) = dim (B.X r) (w357546 Θ) W := fun γ i δ d W hW => by
    obtain ⟨a1, -, -, a2, a3⟩ := (a.G.f.w127998 _ _ _ _ (co γ i δ d)).2 W hW
    rw [show w373349 (fun x z => x ∈ B.X r ∧ z = v481252 γ δ x) W = v481252 γ δ '' W from Set.ext fun T' => exists_congr
      fun T => and_congr_right fun h => (and_iff_right (w368519 hW h)).trans eq_comm] at a1 a2 a3
    exact ⟨a1, a2, congrArg sSup a3⟩
  have mm := fun γ i δ d x h => w031880 (γ := γ) (δ := δ) (x := x) (B := B) w749342 l1 D.symm i d h
  obtain ⟨Γ, hΓ⟩ := w841755.fin
  obtain ⟨T, t1, t2⟩ := v302180 (w912113 x₀.lv B.D (one_dvd 3)) ((x₀.idx B.D).1 M M0).2
  obtain ⟨⟨𝒮, s0, s1⟩, s2⟩ := a.b.w404797 g r M c₀ 𝒯 hg 𝔲 D
  let J := {i : (w810138.w467740 (g + r) × w473129 B.D.n) × w228282.w380327 g r M 𝔲 | i ∈ ((Γ : Set _) ×ˢ T) ×ˢ 𝒮 ∧ w419489 i.1.1 ∧ i.1.2 ∈ B.D.w499190 3}
  have : Fintype J := (((Γ.finite_toSet.prod t1).prod s0).subset fun _ h => h.1).fintype
  choose Z w512847 using fun i : J => w228282.N.w567340 a.G a.l w841755 i.1.2 i.2.2.1
  choose f f1 f2 using fun i : J => w228282.N.w427449 (w228768 (w228282.co M) θ) {z ∈ v481252 i.1.1.1 i.1.1.2 '' V | z.1 ∈ (Z i).Z}
  choose C hC using fun i : J => hC (f i) (ε / (e + 1 : ℕ)) (fun P m => (f1 i P m).1) (by positivity)
  refine ⟨|∑ i, C i| * 3 ^ ε, fun s k N Y F w590009 w362124 h1 h2 h4 => ?_⟩
  obtain ⟨i, F', u1, w780697, w991243⟩ := w228282.N.w546767 (y := (((N + 2) ^ (e + 1) : ℕ) : ℝ) ^ (ε / (e + 1 : ℕ))) C (fun i p => ∃ q ∈ B.X r,
      w478944 (Θ p) (Θ q) ∧ w457948 (w240665 𝔲 q) q = w457948 (w240665 𝔲 p) p ∧ (v481252 i.1.1.1 i.1.1.2 q).1 ∈ (Z i).v129527 ∩ (Z i).Z ∧
        w583508 PP c (v481252 i.1.1.1 i.1.1.2 q) ∧ Q s ((N + 2) ^ (e + 1)) (v481252 i.1.1.1 i.1.1.2 q)) (fun p hp => by
    obtain ⟨a1, -, a3⟩ := h1 p hp
    have m := w368519 hV a1
    obtain ⟨W, w747348, w583709⟩ := s1 _ m.1
    obtain ⟨w462446, -, -, _, -, w810668⟩ := s2 W _ w583709
    obtain ⟨z, w617143, w020316⟩ : ∃ z ∈ v460018 (v482476 g 𝔲, ⊥) p, z.1 ∈ W.Z := ⟨(_, p.2), ⟨(((a.l.w556812 g r).2.2 _ m.1).2.2.2.2.2 𝔲 D.symm).2.2.2.ge
      ⟨_, (w810668.self_of_nhdsWithin m.1).1, rfl⟩, Set.mem_of_eq_of_mem (congrArg (fun τ => w234091.v780494 B.e (B.π τ) p.2)
        (by ext i j; simp [w228282.v918804, w228282.v394629])) (v286093.w529582 (w105584 m))⟩, (w810668.self_of_nhdsWithin m.1).2⟩
    obtain ⟨w209388, -, w574720⟩ := w396265 a l1 D.symm m w617143
    obtain ⟨γ, g1, δ, g2, w731638⟩ := red z w209388
    obtain ⟨⟨γ', w969539, w120277, w393090⟩, δ', w002667, w817409, w029795⟩ := And.intro (hΓ γ g1).2 (t2 δ g2)
    obtain ⟨w087246, -, w105579⟩ := mm _ (w228282.w822929 a.l w393090) _ (w912113 x₀.lv _ h3 w029795) z w209388
    have w358612 := w512847 ⟨((γ', δ'), W), ⟨⟨w969539, w002667⟩, w747348⟩, w120277, w817409⟩ _ w393090 _ ⟨w462446 w617143.1, w020316⟩
    refine ⟨⟨((γ', δ'), W), ⟨⟨w969539, w002667⟩, w747348⟩, w120277, w817409⟩, _, w087246, (w097175 p m _ w087246).2 ⟨_, w393090, _, w029795, z, w617143, rfl⟩, w105579.trans w574720, ?_⟩
    rw [← w873907 a (w228282.w822929 a.l w393090) w120277 _ _ w209388]
    refine ⟨w358612, ?_⟩
    rw [mul_inv_cancel_left, mul_inv_cancel_left]
    exact ⟨w731638, a3 z w617143 γ g1 δ g2⟩) (lt_of_le_of_lt (by
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_div_cancel₀ _ (by positivity), mul_assoc,
        ← Real.mul_rpow (by positivity) (by linarith)]
      exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hε.le) (by positivity)
        (abs_nonneg _)) h4)
  choose! q w087246 w105579 w358612 w862949 w343697 w330112 using w780697
  obtain ⟨w674330, w399631⟩ := i.2.2
  have w165243 := fun p m => h1 p (u1 m)
  obtain ⟨x, v1, v2, v3, w490815⟩ := hC i s (k + Module.finrank ℚ 𝔲) _ (F'.image fun p => v481252 i.1.1.1 i.1.1.2 (q p)) (Nat.one_le_pow _ _ (by omega))
    (Finset.forall_mem_image.2 fun p m => ⟨w343697 p m, fun P o => (f1 i P o).2 _ ⟨⟨_, w418514 hV (w165243 p m).1 (w087246 p m) (w105579 p m), rfl⟩, (w862949 p m).2⟩,
      by rw [(mm _ w674330 _ w399631 _ (w087246 p m)).2.2, w358612 p m, ← w398810 p (w368519 hV (w165243 p m).1), (w165243 p m).2.1], w330112 p m⟩) (by
      rwa [Finset.card_image_of_injOn fun p hp p' hp' e => h2 p (u1 hp) p' (u1 hp') (by
        obtain ⟨b, w277002, w747348⟩ := w105579 p hp
        obtain ⟨b', w583709, w462446⟩ := w203803 (w105579 p' hp')
        rw [← w764554 a w674330 i.1.1.2 (w087246 p' hp'), ← show _ = v481252 _ _ (q p') from e, w764554 a w674330 _ (w087246 p hp), w747348, smul_smul] at w462446
        exact ⟨_, mul_ne_zero w583709 w277002, w462446⟩)])
  obtain ⟨p, m, e0⟩ := Finset.mem_image.1 v2
  have c1 := (tr _ w674330 _ w399631 V hV).1
  obtain ⟨W, w247127, w187560, w850106, w392929, w705478⟩ := ju _ (Z i) x c1 v1 (e0 ▸ (w862949 p m).1) (fun t o => by
    have k := f2 i _ (v3 t o)
    have y := w231901 v1 t o
    obtain ⟨𝓕, w223984, y2⟩ := cl _ c1
    obtain ⟨j, w501625⟩ := Function.ne_iff.1 (n0 _ y.2)
    refine ⟨y2.ge ⟨y, fun f hf => ?_⟩, y.1, funext fun n => ?_⟩
    · obtain ⟨n, P, w822701, -, rfl⟩ := w223984 hf
      exact k P n w822701 fun T hT => (y2.le hT.1).2 _ hf
    have w822701 := (isHomogeneous_monomial (1 : ℂ) ((Z i).deg n)).sub (isHomogeneous_monomial 1 rfl)
    have w372155 : ∀ z : B.P r, w228768 (w228282.co M) θ z ∘ (·, j) = θ z.2 j • w228282.co M z.1 := fun z => funext fun _ => mul_comm _ _
    have := k _ _ (w822701.rename_isHomogeneous (f := (·, j))) fun T hT => by
      rw [eval_rename, w372155, w145791 w822701, map_sub, ← w011656, ← w011656, hT.2.2, sub_self, mul_zero]
    rw [eval_rename, w372155, w145791 w822701, map_sub, ← w011656, ← w011656] at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ w501625))) w490815
  obtain ⟨-, w747348, w583709⟩ := tr _ (w228282.w208700 a.l w674330) _ (inv_mem w399631) W w247127.1
  have pm := w368519 hV (w165243 p m).1
  refine ⟨p, u1 m, _, w747348 w247127, w418514 (w747348 w247127).1 ⟨_, w187560, e0 ▸ w764554 a w674330 _ (w087246 p m)⟩ pm (w203803 (w105579 p m)),
    Set.image_subset_iff.2 fun z o => (w850106 o).elim fun z' h => ?_, w392929.trans w583709.ge, Set.forall_mem_image.2 fun z o => ?_⟩
  · rw [Set.mem_preimage, ← h.2, w764554 a w674330 _ (w368519 hV h.1)]
    exact h.1
  · obtain ⟨w462446, -, w810668⟩ := mm _ (w228282.w208700 a.l w674330) _ (inv_mem w399631) z (w368519 w247127.1 o)
    have w623347 := (mm _ w674330 _ w399631 _ (w087246 p m)).2.2
    rw [e0] at w623347
    have := And.intro (And.intro (w398810 _ w462446) (w398810 z (w368519 w247127.1 o))) (And.intro (And.intro (w398810 p pm) (w398810 _ (w368519 w247127.1 w187560)))
      (And.intro (w705478 z o) (w358612 p m)))
    omega
omit w749342 l1 h3

theorem w325830 (y₀ : w281848) (w079641 : w968803) (w085643 : w790361) (w054659 : w385744) : w608910 := fun am w749342 _ l1 w166225 w097175 w914363 al two ju cn => by
  have key : ∀ g, w810138.w143928 fun M => ∀ r 𝔲 (D : w228282.v974137 g r M 𝔲), 3 ∣ M → ∀ (B : w892357 g) (κ : Type) [Fintype κ] (θ : w295602 B.D.n ℝ → κ → ℂ) 𝒯,
      B.D.Base M θ 𝒯 → _ ∧ _ := fun g => w143928.mono (w143928.v873474 (w143928.v873474 (a.b.w043067 g) (al g)) (w143928.v873474 (w143928.v873474 (w097175 g) (w914363 g)) (ju g)))
      fun M M0 ⟨⟨⟨c₀, 𝒯, hg⟩, al⟩, ⟨w097175, w914363⟩, ju⟩ r 𝔲 D h3 B κ _ θ w942810 hb => show (∀ V (ε : ℝ), v556251 (B.X r) (w357546 (w228768 D.θ θ)) V → 0 < ε →
        ∃ C : ℝ, ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N → (∀ p ∈ F, p ∈ V ∧ dim (B.X r) (w357546 (w228768 D.θ θ)) (v657442 M 𝔲 p) = k ∧
          w228282.w642562.w775760 𝔲 N s.1 p.1 ∧ w219439 B.E N (B.v687841 p) (B.v687841 s)) → (∀ p ∈ F, ∀ q ∈ F, w478944 (w228768 D.θ θ p) (w228768 D.θ θ q) → p = q) →
          C * N ^ ε < F.card → ∃ p ∈ F, v383889 (B.X r) (w228768 D.θ θ) (v657442 M 𝔲) V p) ∧ v347552 (B.X r) (w228768 D.θ θ) (v657442 M 𝔲) (w632472 M) by
    obtain ⟨c₁, PP, c1, R⟩ := x₀.red B.D
    have c0 := lt_min hg.red.1 c1
    have red : ∀ z ∈ B.X r, ∃ γ, w419489 γ ∧ ∃ δ ∈ B.D.w499190 3, w583508 PP (min c₀ c₁) (v481252 γ δ z) := fun z h =>
      let ⟨γ, u, v⟩ := (a.l.w176739 g r).2.2.2.2.2.2 _ (fun τ h => (hg.red.2 τ h).imp fun _ => w228282.N.w506890 c0 (min_le_left _ _)) _ h.1
      let ⟨δ, d, P, m, y, χ, w⟩ := R _ h.2
      ⟨γ, u, δ, d, v, P, m, y, χ, (a.G.f.w032616 _ Unit _ _ χ c1 w).1 _ c0 (min_le_right _ _)⟩
    have L := (l1 g r B).2
    obtain ⟨-, w087246, w105579⟩ := w914363 r 𝔲 D h3 B κ θ w942810 hb
    have w504903 := fun S Q => top (S := S) (Q := Q) a x₀ w749342 l1 h3 hg D hb.model.ne M0 (w097175 r 𝔲 D h3 B κ θ w942810 hb).2 (fun p h =>
      (al r 𝔲 D h3 B κ θ w942810 hb _ p ((L _ p).1 ((l1 g r B).1 𝔲 D.symm p h).1).1 le_sup_right).2)
      (fun W h => (((w087246 ⊤).1 W).1 h).1) w105579 (ju r 𝔲 D h3 B κ θ w942810 hb) red
    refine ⟨fun V ε hV hε => ?_, fun V hV ε hε => ?_⟩
    · obtain ⟨E, e, q⟩ := y₀.pd B.D B.D
      obtain ⟨B₂, rfl⟩ := am (g + g) E
      obtain ⟨n, nb⟩ := w710985 a l1 D.symm x₀ y₀ w749342 two q
      refine (w504903 _ _ (w829085 a x₀ l1 D.symm q y₀ two (a.b.w860498 g r M _ _ hg) hb fun β _ δ ε hε => w529914 a x₀ l1 w079641 c0 hε w085643 w054659 q M0 h3 hb PP)
        n hV hε).imp fun C h s hs k N F n1 hF => ?_
      obtain ⟨γ₁, i₁, δ₁, d₁, r₁⟩ := red s hs
      refine h ⟨_, r₁⟩ k ⌊N⌋₊ N F n1 (Nat.floor_le (by linarith)) fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
      obtain ⟨v, -, ⟨𝔮, n₁, v1, v2⟩, U, n₂, v3, w490815, w269817, v6, w623771⟩ := hF p m
      exact (nb _ s hs p (w368519 hV v) ⟨𝔮, n₁, Nat.cast_le.2 (Nat.le_floor v1), v2⟩ ⟨U, n₂, v3, w490815, w269817, Nat.cast_le.2 (Nat.le_floor v6), w623771⟩
        z u γ₁ γ i₁ i δ₁ d₁ δ d).imp fun _ w => ⟨w.1, w813017 w.2.1 (Nat.pow_le_pow_right (by omega) n.le_succ), w.2.2⟩
    refine (w504903 _ _ (w850652 a l1 D.symm fun β _ δ ε hε => w936508 c0 hε w085643 cn M0 h3 hb PP) 0 hV hε).imp fun C h k N F n1 hF =>
      h () k N N F (Nat.one_le_cast.2 n1) le_rfl fun p m => ⟨(hF p m).1, (hF p m).2.1, fun z u γ i δ d => ?_⟩
    obtain ⟨v, -, n, v1, l, x, v2, v3, w490815⟩ := hF p m
    obtain ⟨w617143, w020316, -⟩ := w396265 a l1 D.symm (w368519 hV v) u
    rw [v657442, ← w020316] at w490815
    obtain ⟨γ₀, g1, δ₀, g2, w, w731638, w969539⟩ := w490815.le (w884074 ((L _ z).2 ((L _ z).1 ((l1 g r B).1 𝔲 D.symm z w617143).1).1).1)
    obtain ⟨w247127, w187560, -⟩ := ((L _ _).2 ((L _ _).1 v2).1).2.2.1 w w731638
    obtain ⟨⟨_, -, -, -, t⟩, _, -, -, -, t'⟩ := And.intro ((w749342 g r B).1 γ₀ (w228282.w822929 a.l g1) δ₀ (w912113 x₀.lv _ h3 g2)) ((w749342 g r B).1 γ i δ d)
    obtain ⟨l', -, -, t1, t2⟩ := t l
    obtain ⟨l'', -, -, w823203, w748634⟩ := t' l'
    obtain ⟨w874698, w673434, w105799, -⟩ := t2 w w247127
    rw [← show z = v481252 γ₀ δ₀ w from w969539] at w874698 w673434 w105799
    obtain ⟨-, t8, t9, -⟩ := w748634 z w874698
    refine ⟨l'', t8 (w673434 ((((L _ _).1 v2).2 w).1 w731638)), w813017 (w823203 _ (t1 _ v3)) (by rw [pow_one]; omega), t9.ge.trans ((Set.image_mono
      (v892529 a x₀ w749342 l1 h3 w079641 w166225 D.symm w874698 (w105799.ge.trans ?_))).trans (w031880 w749342 l1 D.symm i d w617143).2.1.le)⟩
    rintro _ ⟨o, w802905, rfl⟩
    exact w490815.ge ⟨γ₀, g1, δ₀, g2, o, w187560.le w802905, rfl⟩
  exact ⟨fun g => w143928.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).1,
    fun g => w143928.mono (key g) fun M _ h r 𝔲 D h3 B κ _ θ 𝒯 hb => (h r 𝔲 D h3 B κ θ 𝒯 hb).2⟩

end w175273.J
