import P.M42126

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w243304.Q
open Matrix w581521.L w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391 w581521.v169275
open w581521.w243304.P hiding v836415
open w581521.w234091.v747052 (w418333 w096662)
open w581521.w234091 (w892880 w277309 w895498 w608540 w125699 w917721 w587449 w825642 w964141 v674970 w912113)
open w581521.w933418 (v921748 w940399 Eqv w932892 v261831 w524132 v083616 v159054 v836415 w015331 w605271 w467740)
variable {D : w063846} {p d M N j e : ℕ} {v : v921748 p} {V : ValuationSubring ℂ} {C : D.v410370} {T : w534253} {o : w057085 T D} {m : T.w558391} {g g' : T.G}
  {γ γ' : w473129 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ} {E : w427199 D.n ℂ} {c y y' : w295602 D.n ℝ} {𝔱 : w508236 D.n}
open w581521.w933418 (w151962 w581013 w733139 w838313)

theorem w032800 (l : v080436 m A) (a : g ∈ m.Γ) (h : m.w217210 V A x x') : m.w217210 V A (g • x) (g • x') := ⟨h.1.smul a, h.2.1.smul a, fun f r => by
  simpa only [w001073, inv_inv] using h.2.2 _ ((P.v836415 l).w006465 V (inv_mem a) r)⟩
theorem w840864 (n : C.w180751 σ y y' u) (h : γ ∈ D.w499190 3) : C.w180751 σ (v089970 γ y) y' fun N => u N * γ⁻¹.1 := ((v674970 D (w964141 C) σ y y' u n).2.2.1 γ h).2
theorem w359140 (h : w605271 v C y) : w467740 v C N j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem w963817 (γ γ' : w473129 D.n) (y) : v089970 (γ * γ') y = v089970 γ (v089970 γ' y) := by rw [← w149260, ← w149260, ← w149260, ← w354353, ← w418333]; rfl
def w269095 (C : D.v410370) (o : w057085 T D) (m : T.w558391) (v : v921748 p) : Prop := ∀ N j A, N.Coprime p → w794411 v o (3 * N) j A → m.w862183 v.V A →
  w733139 v C (3 * N) j ∧ ∀ x x', w467740 v C (3 * N) j (o.pr x) (o.pr x') ↔ ∃ t t' : ℂˣ, m.w217210 v.V A (t • x) (t' • x')
structure w820043 (C : D.v410370) (o : w057085 T D) (m : T.w558391) (E : w427199 D.n ℂ) (v : v921748 p) : Prop where
  is : Is o 1 C 3 m
  P : w071842 D E
  i : w996845 v E
  G : w161820 m v.V p
  w042049 : 3 ∈ w015331 D.n p
  mk' : w704268 C o m v
  w774495 : w269095 C o m v
  pt : ∀ x, w605271 v C (o.pr x) ↔ ∃ t : ℂˣ, m.w300491 v.V (t • x)
  w553964 : ∀ N j : ℕ, N.Coprime p → ∃ A, w794411 v o (3 * N) j A ∧ v080436 m A ∧ (j = 0 → N ∈ w015331 D.n p → ¬ p ∣ A.relIndex m.Γ) ∧
    ∀ (d : ℕ) η A', d.Coprime p → w940399 D D d (o.mat η) → w794411 v o (3 * N * d ^ 2) j A' → A' ≤ w391106 η A
theorem w448947 (f670928 : w240050.w612598) (e2 : w240050.w348088) (w317680 : w234091.w001289) (w774495 : w363655) (w553964 : w256755) (mk : w692771) (is : Is o 1 C 3 m) :
    ∃ E, w119390 fun _ v => w820043 C o m E v := let ⟨E, P, h⟩ := w314679 f670928 e2 w317680 D
  ⟨E, w423463 (w675419 (w675419 (w675419 h (w736680 (w336578 D.n three_pos))) (w774495 D C 3 T o m three_pos dvd_rfl is).2)
    (w675419 (w553964 D C 3 T o m three_pos dvd_rfl is).2.1 (mk D C 3 T o m three_pos dvd_rfl is))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
def w610166 (C : D.v410370) (o : w057085 T D) (m : T.w558391) (x : T.X) (σ : ℂ ≃+* ℂ) : Prop := σ (C.ζ 3) = C.ζ 3 ∧
  (∃ u, C.w180751 σ (o.pr x) (o.pr x) u) ∧ w256086 C o m x σ ∧ ∀ x' i, o.pr x' = o.pr x → T.ev x' (m.z i) = 1 → w256086 C o m x' σ
theorem w035235 (w331580 : w453791) (w249014 : w481760) (is : Is o 1 C 3 m) (r : m.v542217 w340002 x) (cm : D.w296332 (o.pr x)) :
    (w119390 fun _ v => ∀ σ, w335949 v.V 1 σ → w610166 C o m x σ) ∧ v783488 fun p v => ∀ σ, w335949 v.V p σ → w610166 C o m x σ := by
  obtain ⟨K, _, w609710, fx⟩ := w280832 is r
  obtain ⟨K', _, fx'⟩ := w249014 D C _ 3 cm three_pos dvd_rfl
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K ⊔ K', σ a = a) → w610166 C o m x σ := fun σ f => by
    have a := fx' σ fun a t => f a (le_sup_right (a := K) t)
    have b := fx σ fun a t => f a (le_sup_left (b := K') t)
    refine ⟨a.1, a.2.1, b x w609710, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.w617143 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ K)) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (w609710 i)) (w609710 l))
  exact ⟨w423463 (w331580.1 _ inferInstance) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    w157990 (w531484 (w575378 (w331580.1 _ inferInstance)) (w373280 _)) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem w865992 (w124499 : w778952) (ev : w820043 C o m E v) {s Φ I τ w A' z} (B : w931005 m v.V (p ^ e) s g Φ x I τ) (W : w654877 m v.V τ w) (F : w335949 v.V (p ^ e) σ)
    (f : w256086 C o m x σ) (n₀ : ∃ u, C.w180751 σ (o.pr x) (o.pr x) u) (rc : w007812 v C (o.pr x) (p ^ e) (o.mat g) (3 * N) j) (k : N.Coprime p)
    (l : w794411 v o (3 * N) j A) (L : v080436 m A) (w368920 : m.w862183 v.V A) (le : A' ≤ A ⊓ w391106 g A) (h : γ ∈ D.w499190 3) (q : o.pr z = v089970 γ y)
    (on : w662836 m v.V w A' z) (pt : m.w300491 v.V (s • g • z)) (w510753 : w682062 m v.V Φ A' z)
    (fr : ∀ f ∈ m.B v.V A, v.V.valuation (σ (T.ev z f) - T.ev z f ^ p ^ e) < 1) (n : C.w180751 σ y y' u) : ∃ β ∈ D.w499190 3,
      w467740 v C (3 * N) j (v159054 (w277309 β.1 * o.mat g * w277309 γ.1) y) y' ∧ w822690 v (3 * N) j (w277309 β.1 * o.mat g * w277309 γ.1) (w277309 (u (3 * N * p ^ j))) := by
  obtain ⟨u₀, n₀⟩ := n₀
  obtain ⟨Ψ, a⟩ := f.2 _ _ u₀ n₀
  have z0 := Nat.mul_pos (Nat.mul_pos three_pos (w977447 ev.G.1 k)) (pow_pos ev.G.1.pos j)
  have w617143 := Nat.mul_pos three_pos z0
  obtain ⟨y₂, w188269, n₂, c⟩ := (w964141 C).tot _ σ _ _ u₀ w617143 (Dvd.intro _ rfl) n₀ _ (w309754 z)
  obtain ⟨β, b, rfl, c'⟩ := w355095 n₂ (q ▸ w840864 n h)
  obtain ⟨x₂, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n₂).2.1
  obtain ⟨s', mv⟩ := a.2.2 _ A z0 (w941702 ev.P ev.i l) z x₂ w188269 n₂ c
  obtain ⟨t, cg⟩ := w124499 T m v.V p ev.G e s g Φ x I τ σ Ψ A B F (w501846 ev.P ev.i ev.G.1 ev.mk' f n₀ k l L.2.1 a) L w368920 w A' z _ W le on
    pt w510753 mv fr
  obtain ⟨b', r, r'⟩ := w072620 ev.is b
  refine ⟨β, b, ?_, ?_⟩
  · have := ((ev.w774495 N j A k l w368920).2 (b' • g • z) (b' • x₂)).2 ⟨t, s', by simpa only [T.w067924] using w032800 L r cg⟩
    rwa [w019438 r' x₂, o.eqv, o.eqv, q, r', ← w149260, ← w354353, ← w354353] at this
  · have := w991668 ev.P ev.i γ h (w950208 ev.P ev.i (w340137 ev.P ev.i β.1 (rc σ u₀ F n₀)) (w418333 β.1 _ ▸ w478941 ev.P ev.i (w125699
      (w917721 (c' _ z0) (w587449 w608540 (w917721 (w555095 n₂ _ _ w617143 (Dvd.intro_left _ rfl)) (w917721 (w825642 (Dvd.intro_left _ rfl) c)
        (w125699 (w555095 n₀ _ _ w617143 (Dvd.intro_left _ rfl))))))))))
    rwa [← w418333, Units.inv_mul_cancel_right] at this
theorem w974982 {k : w559729} (r : m.v542217 k x) (f : T.R) : IsAlgebraic k (T.ev x f) :=
  IsIntegral.isAlgebraic ((w810138.w250134.w912447 (algebraMap k ℂ)).2 fun O h => m.w082776 (T.ev x : T.R →+* ℂ) O
    (m.w349825 (S := O.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ O))
      ((w810138.w250134.w912447 (algebraMap k ℂ)).1 ((mem_algebraicClosure_iff.1 c.2).tower_top k).isIntegral O h)) fun i => h ⟨_, r i⟩) (m.w159352 f))
theorem w640040 (h : m.w300491 V x) {i} (u : V.valuation (T.ev x (m.z i)) = 1) : ∃ t : ℂˣ, m.w300491 V (t • x) ∧
    ∀ l, T.ev (t • x) (m.z l) = T.ev x (m.z l) / T.ev x (m.z i) :=
  ⟨(Units.mk0 (T.ev x (m.z i)) fun z => by simp [z] at u)⁻¹, w614051 h (by simp [u]), fun l => (m.w617143 l _ x).trans (by simp [div_eq_inv_mul])⟩
theorem w178477 (inj : w256031) (w430715 : w348657) (w828618 : w051211) (w124499 : w778952) (ev : w820043 C o m E v) (r : m.v542217 w340002 x) (pt : m.w300491 v.V x)
    (fx : ∀ σ, w335949 v.V 1 σ → w610166 C o m x σ) (rc : w007812 v C (o.pr x) 1 1 (3 * N) j) (k : N.Coprime p) (l : w794411 v o (3 * N) j A) (L : v080436 m A)
    (w368920 : m.w862183 v.V A) : w581013 v C N j := by
  intro K σ y u w022064 w711549 w583643 n
  have F : w335949 v.V 1 σ := fun a h al => by rw [pow_one]; exact w711549 a h (al.tower_top K)
  obtain ⟨I, τ, c⟩ := (inj T m v.V p ev.G _).1 pt
  obtain ⟨w, W⟩ := w430715 T m v.V p ev.G x I τ c
  obtain ⟨z, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
  obtain ⟨t, h⟩ := (ev.pt z).1 w583643
  obtain ⟨i, un⟩ := w741062 h
  obtain ⟨t', h', q⟩ := w640040 h un
  obtain ⟨g, a, on⟩ := w828618 T m v.V p ev.G w W.1 A L.1 _ h'
  obtain ⟨γ, b, b'⟩ := (w160604 ev.is).1 a
  have rk : m.v542217 K (g • t' • t • z) := fun l => by
    obtain ⟨_, ε, w644741, -⟩ := ev.is.w644741
    obtain ⟨s, w644741⟩ := w644741 (t • z)
    rw [← m.w053239 l g a, T.w231077, q, w644741, w644741, mul_div_mul_left _ _ fun z => by simp [w644741, z] at un, ← Finset.prod_div_distrib, w221738, w782745]
    exact prod_mem fun _ _ => w022064 _ _
  obtain ⟨β, d, sp, w412269⟩ := w865992 w124499 ev (w793777 inj ev.G c r) W (by simpa using F) (fx σ F).2.2.1 (fx σ F).2.1 (by simpa using rc) k l L w368920
    (le_inf le_rfl fun _ h => by simpa using h) b (by rw [w019438 b', w782745, w782745]) on (by simpa using on.1)
    ⟨1, one_mem _, by simp, fun i => by simpa using m.w152723 L.2.1 (m.w643224 _ i)⟩
    (fun f h => by simpa using w711549 _ (w263381 on.1.1 h) (w974982 rk f)) n
  rw [map_one, mul_one, ← w418333, ← Units.val_mul] at sp w412269
  have := (w445694 ev.P ev.i ev.G.1 (Nat.mul_pos three_pos (w977447 ev.G.1 k)) (w555095 n)).1 (w950208 ev.P ev.i (w398216 ev.P ev.i
    (w721433 (((ev.w774495 N j A k l w368920).1 _ _ (w359140 w583643)).2 _ (mul_mem d b) (w149260 (β * γ) _ ▸ sp)))) w412269)
  exact ⟨(w340245 (w555095 n) (Nat.mul_pos three_pos (w977447 ev.G.1 k)) (Dvd.intro_left _ rfl)).2 (w125699 (w666457 k (w196704
    (Dvd.intro_left _ rfl) this.1))), w086039 (n := D.n) ▸ (w741378 ev.P ev.i).2 (((w741378 ev.P ev.i).1 this.2).v480196.v376620 (by noncomm_ring))⟩
theorem w663470 {S : w911996} (al : w933418.w588762 S) (D : w063846) :
    w119390 fun _ v => ∀ d α y, w940399 D D d α → w605271 v (S.C D) y → w605271 v (S.C D) (v159054 α y) :=
  (al D D).imp fun _ h => ⟨h.1, fun p a b V _ l => (h.2 p a b ⟨V, l⟩).2.1⟩
theorem w643955 (f670928 : w240050.w612598) (e2 : w240050.w348088) : w884982 := by
  intro _ w317680 w845117 w050328 w124419 _ inj _ w430715 w828618 w124499 w774495 w331580 w249014 w072722 w553964 mk rec w374330 w895915 S al D c 𝔱 w641148
  obtain ⟨T, o, m, is⟩ := w719260 w845117 (S.C D)
  obtain ⟨x, rfl, r⟩ := (w774495 D _ 3 T o m three_pos dvd_rfl is).1 c (w072722 D c 𝔱 w641148).1
  obtain ⟨E, ev⟩ := w448947 f670928 e2 w317680 w774495 w553964 mk is
  have h := w675419 (w675419 ev (w736680 ((w124419 T m m).2 x r))) (w035235 w331580 w249014 is r (w072722 D _ 𝔱 w641148).1).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 ⟨S⟩ w641148
  refine ⟨w423463 (w675419 h r1) ?_, w157990 (w531484 (w531484 r2 (w895915 S al D _ 𝔱 3 T o m w641148 three_pos dvd_rfl is))
    (w575378 (w675419 h (w675419 (w374330 D _ 3 T o m three_pos dvd_rfl is) (w663470 al D))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, w899098, -⟩ := ev.w553964 M 0 (w105710 hp a)
    exact w178477 inj w430715 w828618 w124499 ev r pt fx (rc _ (w722621 ev.w042049 a)) (w105710 hp a) l L (w050328 T m v.V p ev.G A L (w899098 rfl a))
  rintro p v hp ⟨⟨rc, w368920⟩, ⟨⟨ev, pt⟩, fx⟩, w374330, w236842⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.w553964 M j k
  have w427540 := ev.w774495 M j A k l (w368920 M j A k l)
  refine ⟨w427540.1, w178477 inj w430715 w828618 w124499 ev r pt fx (rc _ j ((w105710 hp ev.w042049).mul_left k)).1 k l L (w368920 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have w475049 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.w553964 _ j w475049
  obtain ⟨t, t', cg⟩ := ((ev.w774495 _ j A' w475049 l' (w368920 _ j A' w475049 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (w374330 w236842 d k' (.inr fun N => w368920 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (w427540.2 _ _).2 ⟨t, t', T.w067924 η t z ▸ T.w067924 η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [w001073, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.w708764.2 ⟨fun a q => by
    rw [← w735624, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, w735624,
      (m.w708764.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.w708764.1 ((iso.1 _).1 ((v074746 η f).symm ▸ w046100 bot_le h))).2⟩)
theorem w927731 {w A'} (le : A' ≤ A) (h : w662836 m V w A' x) : w662836 m V w A x := ⟨h.1, fun f r => h.2 f (w046100 le r)⟩
theorem w747290 (w828618 : w051211) (G : w161820 m V p) {w} (W : m.v878938 V w) (op : A ∈ T.Op) (pt : m.w300491 V x) :
    ∃ g ∈ m.Γ, ∀ A' ∈ T.Op, ∃ η ∈ A, w662836 m V w A' ((η * g) • x) := by
  by_contra! h
  haveI := m.w836007 op
  choose B w747348 w583709 using fun q : m.w309457 A => h _ (inv_mem q.out.2)
  obtain ⟨g, a, on⟩ := w828618 T m V p G w W _ (m.v566075 B w747348) x pt
  obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨g, a⟩⁻¹
  exact w583709 (⟨g, a⟩⁻¹ : m.Γ) t.1.1 t.2 (by simpa [e] using w927731 (inf_le_right.trans (iInf_le B _)) on)
theorem w998959 (f670928 : w240050.w612598) (e2 : w240050.w348088) : w301744 := by
  rintro _ w317680 _ _ _ _ w828618 w124499 w774495 w331580 w249014 w072722 w553964 mk rec w895915 S al D c 𝔱 _ T o m w641148 M0 w654583 is rfl
  obtain ⟨x₀, rfl, r⟩ := (w774495 D _ 3 T o m M0 w654583 is).1 c (w072722 D c 𝔱 w641148).1
  obtain ⟨E, ev⟩ := w448947 f670928 e2 w317680 w774495 w553964 mk is
  refine w157990 (w531484 (w531484 (rec D (S.C D) _ 𝔱 ⟨S⟩ w641148).1.2 (w895915 S al D _ 𝔱 3 T o m w641148 M0 w654583 is))
    (w531484 (w575378 ev) (w035235 w331580 w249014 is r (w072722 D _ 𝔱 w641148).1).2)) ?_
  rintro p v hp ⟨⟨rc, w368920⟩, ev, fx⟩ s δ Φ x I τ w y ty w322294 w617143 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (w170906 m.op.1 δ)
  obtain ⟨g, a, k⟩ := w747290 w828618 ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.w231077 η, (m.w708764.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.w553964 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (w170906 L.1 δ))
  have le : A ⊓ w391106 δ A ≤ m.Γ ⊓ w391106 δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, w694113⟩ := h _ (mul_mem b.1 a) (w927731 le on)
  obtain ⟨γ, d, d'⟩ := (w160604 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (w160604 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : w335949 v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, w412269⟩ := w865992 (e := 1) w124499 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ w322294 w617143) (w322294 ▸ (fx σ F').2.1)
    (by simpa [w322294] using (rc _ j ((w105710 hp ev.w042049).mul_left c)).2 _ ty) c l L (w368920 M j A c l) le_rfl d (w019438 d' y) on p1
    ⟨ε, w046100 le e1, e2, fun i => w046100 le (w694113 i)⟩ (fun f h => by simpa using F _ (w263381 on.1.1 h)) n
  rw [show w277309 β.1 * o.mat δ * w277309 γ.1 = w277309 (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, w418333, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp w412269
  exact ⟨_, mul_mem q f, by rwa [← w149260, ← w354353], (w445694 ev.P ev.i hp (Nat.mul_pos three_pos (w977447 hp c)) (w555095 n)).1 w412269⟩

end w581521.w243304.Q
