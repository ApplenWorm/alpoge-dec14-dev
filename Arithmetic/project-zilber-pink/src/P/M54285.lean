import P.M58395

set_option autoImplicit false
noncomputable section
namespace w581521.w167885.w864864
open Matrix MvPolynomial NumberField w581521.w933418 w128585
open Subring (inclusion closure)
variable {D : w063846} {C : D.v410370} {s : v088177} {K : w559729} {W : w128585 D C s K} {y y' : w295602 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : w427199 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → w427199 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : v921748 p} {H : w692049.w555103 s.N l}
variable (A : W.w706838 H N)
include A
theorem w222108 (w278648 : w877933) {R : Type} [CommRing R] (φ : W.S j →+* R) : w957932 (φ ∘ (W.P j).t) ↔ φ.Etale :=
  ((w278648 _ _ _ (A.w368920 j).1).2.2.2.1 R φ).1
theorem w159339 {γ : w473129 D.n} (m : γ ∈ D.w499190 3) : ∃ y y' u, C.w180751 (.refl ℂ) y y' u ∧ W.w696799 (.refl ℂ) u (W.π (w277309 γ.1)).toRingEquiv := by
  obtain ⟨y, k, -⟩ := A.den ∅
  obtain ⟨Ψ, t⟩ := A.act _ _ _ _ (fun _ _ => rfl) (w291326 (inv_mem m) k)
  refine ⟨_, _, _, w291326 (inv_mem m) k, ?_⟩
  rwa [show (W.π (w277309 γ.1)).toRingEquiv = Ψ from RingEquiv.ext fun a => A.ext fun x z e => by
    obtain ⟨M, L, h⟩ := A.w441847 a
    have := (t.lv M L a).2 h _ _ _ z (w291326 (inv_mem m) (w893910 m e.1)) w608540 ((A.w355939 m e.1).1 e)
    rwa [← w963817, inv_mul_cancel, v834731] at this]
theorem w174529 (w278648 : w877933) (w107538 : w951829) (k : w940399 D D d α) (h : w779472 W j j' α S) (r : W.v031281 V M j S) : (inclusion h.1).Etale := by
  have w459056 := (w222108 A w278648 _).2 r.w368920
  obtain ⟨⟨e, du⟩, q⟩ := w107538 _ _ _ w459056
  have hd : ∀ b (a : S), W.d j b a = e b a := fun b a => by
    have := (q e du).2 W.F S.subtype ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom)
      (fun x y => ((W.d j b).leibniz x.1 y.1).trans (by rw [smul_eq_mul, smul_eq_mul, mul_comm y.1]; rfl)) a
    refine this.trans ((Finset.sum_congr rfl fun c _ => ?_).trans (Finset.sum_ite_eq_of_mem _ b (fun c => (e c a).1) (Finset.mem_univ b)))
    rw [show ((W.d j b).toLinearMap.toAddMonoidHom.comp S.subtype.toAddMonoidHom) ((inclusion r.le ∘ (W.P j).t) c) = _ from
      ((A.w368920 j).2.2.2.1 b _).symm, ((A.w368920 j).2.1.dt b c).1]
    split_ifs <;> simp
  let φ : W.S j' →+* S := ((W.π α : W.F →+* W.F).comp (W.S j').subtype).codRestrict S fun a => h.1 ⟨a, a.2, rfl⟩
  obtain ⟨ρ, hρ⟩ := w569985 (A.w368920 j').2.1 (A.w368920 j').2.2.1.1
  have m := (A.hk j j' d α k).1
  let ci : w427199 s.N S := of fun a b => ⟨_, (h.2 a b).1⟩
  have J : (of fun b i => e i (φ ((W.P j').t b))) * ((W.P j).l.map (inclusion r.le) * (ci * ρ.map φ : Matrix _ _ S) : Matrix _ _ S) = 1 :=
    Matrix.map_injective S.subtype_injective (by
      dsimp only
      rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_one _ (map_zero _) (map_one _)]
      refine (congrArg₂ _ ((congrArg₂ _ (Matrix.ext fun b i => (hd i _).symm) rfl).trans m.jac.symm) rfl).trans ?_
      rw [Matrix.mul_assoc]
      refine (congrArg₂ _ rfl (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 m.lie.1))).trans ?_
      exact Matrix.map_mul.symm.trans (by rw [hρ, Matrix.map_one _ (map_zero _) (map_one _)]))
  exact w615368 (φ := φ) (fun _ => rfl) _ ((w222108 A w278648 φ).1 (((w278648 _ _ _ w459056).2.2.2.2 inferInstance).2 e _ du
    ((isUnit_transpose _).1 (.of_mul_eq_one _ J))))
theorem w582744 (w278648 : w877933) (r : W.v031281 V M' j' S') : ∃ e : W.pS α (W.S j') ≤ W.pS α S', IsNoetherianRing (W.pS α (W.S j')) ∧
    IsIntegrallyClosed (W.pS α (W.S j')) ∧ (inclusion e).Etale :=
  have q := w278648 _ _ _ (A.w368920 j').1
  have := q.1
  have := (q.2.2.2.2 inferInstance).1
  ⟨Set.image_mono r.le, isNoetherianRing_of_ringEquiv _ (e721402 (W.S j') _), .of_equiv (e721402 (W.S j') _),
    w615368 (φ := (e721402 S' _).toRingHom.comp (inclusion r.le)) (fun _ => rfl) _ (w993818 r.w368920 (.of_bijective (e721402 S' _).bijective))⟩
variable (P : W.w022746 N v)
include P
theorem w475781 (r : W.v031281 v.V M j S) (h : v821721 v.V σ) (k : C.w180751 σ y y' u) (t : W.w696799 σ u Ψ) : W.v031281 v.V M j (S.map Ψ.toRingHom) := by
  have fx : ∀ a ∈ W.S j, Ψ a = a := w975370 A (w545617 A P h) t
  have le : W.S j ≤ S.map Ψ.toRingHom := fun a m => ⟨a, r.le m, fx a m⟩
  have cs : w220534 W.F v.V.toSubring = (w220534 W.F v.V.toSubring).map Ψ.toRingHom :=
    le_antisymm (fun a m => ⟨_, (w228468 t h a m).2, Ψ.apply_symm_apply a⟩) (by rintro _ ⟨a, m, rfl⟩; exact (w228468 t h a m).1)
  obtain ⟨L, SL, g, w778375, w586492, gi, w902116⟩ := r.w955998
  have lv := fun a => (t.lv M L a).1
  have fs : ∀ τ : ℂ ≃+* ℂ, W.v869863 (S.map Ψ.toRingHom) τ → W.v869863 S ((σ.trans τ).trans σ.symm) := fun τ f c m =>
    σ.symm_apply_eq.2 (f (v728589 σ c) ⟨_, m, t.cs c _ rfl⟩)
  have w177507 : S.map Ψ.toRingHom ≤ W.v080436 M := by rintro _ ⟨a, m, rfl⟩; exact (lv a).2 (SL m)
  refine ⟨le, ?_, fun b m => ?_, ⟨L, w177507, Ψ g, (lv g).2 w778375, (map_ne_zero Ψ).2 w586492, ?_, ?_⟩, fun τ => ⟨fun f => ?_, fun f => ?_⟩⟩
  · rw [show inclusion le = (e721402 S Ψ.toRingHom).toRingHom.comp (inclusion r.le) from RingHom.ext fun a => Subtype.ext (fx a a.2).symm]
    exact w993818 r.w368920 (.of_bijective (e721402 S _).bijective)
  · rw [cs, ← Subring.map_sup]
    exact ⟨Ψ.symm b, r.full ⟨(lv _).1 ((Ψ.apply_symm_apply b).symm ▸ m.1), v959090 Ψ.symm.toRingHom (fun a n => (w228468 t h a n).2)
      (fun i l => Ψ.symm_apply_eq.2 (t.fx i l).symm) m.2⟩, Ψ.apply_symm_apply b⟩
  · rw [cs, ← Subring.map_sup, ← map_inv₀]
    exact w549229 Ψ.toRingHom (fun a m => w708049 ⟨a, m, rfl⟩) gi
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, e⟩ := w902116 a m
    exact ⟨n, by simpa using v959090 Ψ.toRingHom (fun a n => (w228468 t h a n).1) t.fx e⟩
  · obtain ⟨x, x', w, w456038, c1⟩ := (r.w609940 _).1 (fs τ f)
    obtain ⟨x₁, u₁, w475049, c2⟩ := w178232 k L.1 L.2 (C.wf _ _ _ _ w456038).1
    obtain ⟨x₂, w188269, w303567, w915672⟩ := w178232 k L.1 L.2 (C.wf _ _ _ _ w456038).2.1
    obtain ⟨u', w824431, -, w905775⟩ := w104479 w475049 L.1
    have := C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ w824431 w456038) w303567
    rw [show (σ.symm.trans ((σ.trans τ).trans σ.symm)).trans σ = τ from RingEquiv.ext fun x => by simp] at this
    exact ⟨_, _, _, this, w917721 (w204442 (w917721 w915672 (w125699 c2)) (w204442 c1 w608540)) (by rwa [one_mul])⟩
  · rintro _ ⟨a, m, rfl⟩
    have w391106 := (r.w609940 _).2 (f.imp (fs τ) fun e => w116623 (w116623 h e) (w239863 h)) a m
    refine w237743 A (w529922 A P le f) L ((lv a).2 (SL m)) (w890169.2 fun Θ z z' w w456038 c1 t1 => ?_)
    obtain ⟨b, e⟩ := (Ψ.trans Θ).surjective (Ψ a)
    have bL : Ψ b ∈ W.v080436 M := (t1.lv M L _).1.1 (e.symm ▸ (lv a).2 (SL m) : (Ψ.trans Θ) b ∈ _)
    refine (congrArg (Ψ.trans Θ) (A.ext' ∅ fun x z z' _ e1 e2 => ?_)).trans e
    obtain ⟨x₁, u₁, w475049, c2⟩ := w178232 k L.1 L.2 e1.1
    obtain ⟨x₂, w₁, w303567, w915672⟩ := w178232 w456038 L.1 L.2 (C.wf _ _ _ _ w475049).2.1
    obtain ⟨u', w824431, w905775, -⟩ := w104479 k L.1
    obtain ⟨x₃, w188269, w353047, w383179⟩ := w178232 w824431 L.1 L.2 (C.wf _ _ _ _ w303567).2.1
    obtain ⟨u₃, w629055, w550517, -⟩ := w104479 w353047 L.1
    have f1 := (t1.lv M L _).2 bL _ _ _ _ w303567 w915672 ((t.lv M L b).2 ((lv b).1 bL) _ _ _ _ w475049 c2 e2)
    have f2 := (t.lv M L a).2 (SL m) _ _ _ _ w629055 (w132424 w550517 (w917721 (w204442 w383179 w608540) w905775)) (w391106 _ _ _ _
      (C.mul _ _ _ _ _ _ _ (C.mul _ _ _ _ _ _ _ w475049 w303567) w353047) (w917721 (w204442 w383179 (w204442 (w917721 w915672 c1) c2)) (by rwa [one_mul])) e1)
    rw [← e] at f2
    simpa using f2.v584265 f1
theorem w728716 (r : W.v031281 v.V M j S) {γ : w473129 D.n} (m : γ ∈ D.w499190 3) : W.v031281 v.V M j (W.pS (w277309 γ.1) S) :=
  let ⟨_, _, _, k, t⟩ := w159339 A m; w475781 A P r (fun _ _ => Iff.rfl) k t
theorem w981763 (r : W.v031281 v.V M j S) (j') : W.v031281 v.V M j (S ⊔ W.S j') := A.w855678 r.le j' ▸ w589990 A P r _ (A.w455429 w150567 (A.w096560 j))
theorem w576316 (w278648 : w877933) (w107538 : w951829) (glue : w635875) (w754151 : w397094) (k : w940399 D D d α) (h : w779472 W j j' α S) (r : W.v031281 v.V M j S)
    (e : M' * d ^ 2 ∣ M) (r' : W.v031281 v.V M' j' S') : W.v031281 v.V M j (S ⊔ W.pS α S') := by
  obtain ⟨le, n1, w570428, w074350⟩ := w582744 (α := α) A w278648 r'
  obtain ⟨L, SL, g, w778375, w586492, gi, w902116⟩ := r'.w955998
  have lv : ∀ {a}, a ∈ W.v080436 M' → W.π α a ∈ W.v080436 M := fun m => w086218 e (A.w470172 k m)
  have w912599 : ∀ {T U : Subring W.F} {a}, W.pS α T ≤ U → a ∈ W.w473227 (T ⊔ w220534 W.F v.V.toSubring) → W.π α a ∈ W.w473227 (U ⊔ w220534 W.F v.V.toSubring) :=
    fun {T U _} q => w549229 (W.π α : W.F →+* W.F) (sup_le (α := Subring W.F) (c := (W.w473227 _).comap _)
      (fun a m => w708049 (le_sup_left (a := U) (q ⟨a, m, rfl⟩)))
      (w647731 fun c m => Subring.mem_comap.2 (w708049 (le_sup_right (a := U) (((W.π α).commutes c).symm ▸ w320738 m : W.π α _ ∈ _)))))
  have w656176 : ∀ a ∈ S', ∃ n, W.π α g ^ (n + 1) * W.π α a ∈ W.w473227 (S ⊔ w220534 W.F v.V.toSubring) := fun a m =>
    (w902116 a m).imp fun n f => by rw [← map_pow, ← map_mul]; exact w912599 h.1 (w768119 A.w112907 f)
  have g1 := (map_ne_zero (W.π α)).2 w586492
  refine w687194 A P r le_sup_left (glue _ _ _ _ h.1 le n1 w570428 (w174529 A w278648 w107538 k h r) w074350).1 (w099386 r.w955998 le_sup_left
    (sup_le r.w955998.2.1 (by rintro _ ⟨a, m, rfl⟩; exact lv (SL m))) (lv w778375) g1 ?_ (map_inv₀ (W.π α) g ▸ w912599 le_sup_right gi)
    fun U q i => sup_le ((le_sup_left.trans w708049).trans q) ?_) fun σ f q => sup_le q ?_
  · obtain ⟨n, f⟩ := w656176 1 (one_mem _)
    rw [map_one, mul_one] at f
    exact w993411.2 (.of_pow n.succ_pos (w993411.1 f))
  · rintro _ ⟨a, m, rfl⟩
    obtain ⟨n, f⟩ := w656176 a m
    have := mul_mem (pow_mem i (n + 1)) (q f)
    rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ g1)] at this
  · rintro _ ⟨a, m, rfl⟩
    refine w055819 A r.w955998.1 (lv (SL m)) fun y y' u z w456038 c ev => ?_
    obtain ⟨u', w475049, -, c'⟩ := w202733 w754151 k w456038 e L r.w955998.1.1 c
    exact (A.pull d α k y' (C.wf _ _ _ _ w456038).2.1 a _).2 ((r'.w609940 σ).2 (f.imp_left fun f c n => f c (le_sup_right (a := S)
      ⟨_, n, (W.π α).commutes c⟩)) a m _ _ _ _ w475049 c' ((A.pull d α k y ev.1 a z).1 ev))
theorem w801649 [Fact p.Prime] (w754151 : w397094) (reg : w672629) (w043961 : w749992) (w499190 : w681056) (k : w940399 D D d α) (c : M.Coprime p) (e : 3 * d ^ 2 ∣ M) :
    ∃ S, W.v031281 v.V M j S ∧ w779472 W j j' α S ∧ S ≤ W.w473227 (W.S j ⊔ W.pS α (W.S j') ⊔ w220534 W.F v.V.toSubring) := by
  classical
  have L : w143928 M := ⟨Nat.pos_of_ne_zero fun z => P.pr.1.one_lt.ne' (by simpa [z] using c), (dvd_mul_right _ _).trans e⟩
  have hi := P.iso d (c.coprime_dvd_left (((dvd_pow_self d two_ne_zero).mul_left 3).trans e))
  obtain ⟨w087246, w105579, w358612, -, w862949⟩ := ((reg D C s K W l H N A j j').2.2 d α k).2 _ hi
  have w : ∀ σ, v821721 v.V σ → (∀ l, W.ζ α l / W.ζ 1 (W.i j) ∈ w682062 W M σ) ∧ ∀ a b, W.c j j' α a b ∈ w682062 W M σ := fun σ h =>
    ⟨fun l => w890169.2 fun Ψ y y' u w456038 c1 t => let ⟨_, w475049, c2, _⟩ := w202733 w754151 k w456038 e w218894 L.1 c1; t.hk d α α _ _ _ k k w475049 c2 _ l,
    fun a b => w055819 A L (w086218 e (w087246 a b).2.1) fun y y' u z w456038 c1 => let ⟨_, w475049, c2, _⟩ := w202733 w754151 k w456038 e w218894 L.1 c1
      (w043961 D C s K W l H N A j j' σ d α α y y' u _ (w545617 A P h) k w456038 w475049 c2).2.1 a b z⟩
  have un := (isUnit_iff_isUnit_det _).1 (A.hk j j' d α k).1.lie.1
  let x : Bool × Fin s.N × Fin s.N → W.F := fun t => (bif t.1 then (W.c j j' α)⁻¹ else W.c j j' α) t.2.1 t.2.2
  have w804753 : ∀ σ, v821721 v.V σ → ∀ t, x t ∈ w682062 W M σ := by
    rintro σ h ⟨_ | _, a, b⟩
    · exact (w σ h).2 a b
    refine w890169.2 fun Ψ y y' u w456038 c1 t => ?_
    have f : Ψ.toRingHom.mapMatrix (W.c j j' α) = W.c j j' α := Matrix.ext fun a b => w890169.1 ((w σ h).2 a b) Ψ y y' u w456038 c1 t
    have := congrArg Ψ.toRingHom.mapMatrix (nonsing_inv_mul _ un)
    rw [map_mul, map_one, f] at this
    exact (congrFun (congrFun (inv_eq_left_inv this) a) b).symm
  choose n hn using fun t => w862949 (x t) (by rcases t with ⟨_ | _, a, b⟩; exacts [(w087246 a b).2, (w087246 a b).1])
  have w384032 : W.S j ⊔ W.B v.V.toSubring M (W.i j) ≤ W.v080436 M := sup_le (A.w936024 L.2) inf_le_left
  have w097175 : W.S j ⊔ W.B v.V.toSubring (3 * d ^ 2) (W.i j) ≤ W.S j ⊔ W.B v.V.toSubring M (W.i j) :=
    sup_le_sup_left (inf_le_inf_right _ (w086218 e)) _
  obtain ⟨S, r, le, E⟩ := w499190 D C s K W l H N A p v P M j (Finset.univ.image (Sum.elim (fun l => W.ζ α l / W.ζ 1 (W.i j))
    fun t => W.h (W.i j) j' α ^ (n t + 1) * x t)) L c (by
      simp only [Finset.mem_image]
      rintro _ ⟨l | t, -, rfl⟩
      · have := w097175 (le_sup_right (a := W.S j) ⟨A.w268876 k _ l, hi.2 α k _ l⟩)
        exact ⟨this, fun σ h => w237743 A (w545617 A P h) L (w384032 this) ((w σ h).1 l)⟩
      · exact ⟨w097175 (hn t), fun σ h => w237743 A (w545617 A P h) L (w384032 (w097175 (hn t))) (mul_mem (pow_mem (v132512 (fun a => w890169.2
          fun _ _ _ _ _ _ t => w329774 A (w545617 A P h) t a) (w σ h).1 _) _) (w804753 σ h t))⟩)
  have E' := fun t => E _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))
  have m : W.h (W.i j) j' α ∈ S := v132512 (fun a => r.le (A.w011437 a)) (fun l => E' (.inl l)) _
  exact ⟨_, w589990 A P r m w105579, ⟨A.w262106 k (A.w096560 j) (fun a => w151181 m (r.le (A.w011437 a))) (w151181 m (r.le (A.w842204.1 le_rfl).2.1))
    (fun l => w151181 m (E' (.inl l))) (w116771 m), fun a b => ⟨⟨_, E' (.inr (true, a, b))⟩, _, E' (.inr (false, a, b))⟩⟩,
    w141192 m w105579 (le.trans (sup_le ((le_sup_left.trans le_sup_left).trans w708049)
      (inf_le_right.trans (w768119 (A.w112907.trans (sup_le_sup_right le_sup_left _)))))) w358612.2⟩
omit A P in
theorem w409117 (w278648 : w877933) (w107538 : w951829) (glue : w635875) (w754151 : w397094) (reg : w672629) (w043961 : w749992) (w499190 : w681056) : w008826 :=
  fun _ _ _ _ _ _ _ _ A _ _ _ P _ => ⟨w536491 A P, fun _ _ r => ⟨w981763 A P r, fun _ => w728716 A P r, fun _ _ _ _ _ => w475781 A P r⟩,
    fun _ _ _ _ k c => ⟨w801649 A P w754151 reg w043961 w499190 k c, fun _ h r => ⟨w174529 A w278648 w107538 k h r, fun _ _ => w576316 A P w278648 w107538 glue w754151 k h r⟩⟩⟩
end w581521.w167885.w864864
