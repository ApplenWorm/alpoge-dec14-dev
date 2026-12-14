import P.M52353

set_option autoImplicit false
noncomputable section
namespace w399838.w561525.v129527
open w581521 w581521.w063846 w581521.w240050 w581521.w240050.w298079 Matrix Complex Filter Topology
open w810138 (w478944)
open w964983 (v930430 w379299)
open w964983.P (w350410)
open v783488.w851393 (w206181)

section
variable {D : w063846} {K : w151962 D} (H : w947202) {k w r M : ℕ} {θ θ' θ₂ : w295602 D.n ℝ → Fin r → ℂ} {ψ ψ₂ : w295602 D.n ℝ → w295602 D.n ℝ} {J J₂ f f' : w585939 D}
  {x y : w295602 D.n ℝ} {z z' : ℂ × w295602 D.n ℂ} {ξ : w295602 D.n ℂ} {d d₂ : w773707 D} {g e : w427199 D.n ℝ} {σ : ℂ ≃+* ℂ} {γ : w473129 D.n}
variable (K k θ θ' ψ J x z ξ) in
def w299855 : Prop := ∀ i, w861256 K k (θ' · i) z =ᶠ[𝓝[D.X] x] v504839 k ψ J (w861256 K k (θ · i) (0, ξ))
variable (K k θ x ξ σ) in
def v747052 : Prop := ∃ (d : w773707 D) (θ' : _) (ψ : _) (J : _) (z : _), d.σ = σ ∧ K.w031389 d k θ θ' ∧ w859874 K k θ θ' ψ J d.y' ∧ ψ d.y' = x ∧ w299855 K k θ θ' ψ J d.y' z ξ
section
variable {R : Type} [Field R] [CharZero R]
theorem rep (l : w295602 D.n R →ₗ[R] R) : ∃ w, ∀ a, l a = w ⬝ᵥ w825663 D.L R *ᵥ a := by
  obtain ⟨w, h⟩ := vecMul_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (L.w084195 (R := R) D.mem).isUnit) fun i => l (Pi.single i 1)
  exact ⟨w, fun a => by rw [dotProduct_mulVec, show w ᵥ* _ = _ from h, v072991 a, map_sum, ← v072991 a]; simp [dotProduct, mul_comm]⟩
theorem v253188 {w : w295602 D.n R} (h : ∀ a, w ⬝ᵥ w825663 D.L R *ᵥ a = 0) : w = 0 :=
  eq_zero_of_vecMul_eq_zero (L.w084195 D.mem) (dotProduct_eq_zero _ fun a => (dotProduct_mulVec _ _ _).symm.trans (h a))
theorem w323419 (l : w295602 D.n R →ₗ[R] R) (h : ∀ u v, l (ad D.L R u *ᵥ v) = 0) (x : w295602 D.n R) : l x = 0 := by
  obtain ⟨w, e⟩ := rep l
  rw [e, L.w891079, show ad D.L R w = 0 from mulVec_injective (funext fun u => by
    rw [L.w605519, v253188 (w := ad D.L R u *ᵥ w) fun v => by rw [L.w519622, ← e, h, neg_zero], neg_zero, zero_mulVec]), zero_mul, trace_zero]
end
theorem v833398 {V : Submodule ℝ (w295602 r ℝ)} {A : w427199 r ℝ} {x : w295602 r ℝ} (h : ∀ t : ℝ, NormedSpace.exp (t • A) *ᵥ x - x ∈ V) : A *ᵥ x ∈ V :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun l m => (w620167.w287158 A x l).unique
    ((hasDerivAt_const 0 (l x)).congr_of_eventuallyEq (.of_forall fun t => sub_eq_zero.1 ((map_sub l _ _).symm.trans
      ((Submodule.mem_dualAnnihilator l).1 m _ (h t)))))
theorem v888293 (A B : w427199 r ℝ) : (A * B).map ofReal = A.map ofReal * B.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem w636683 (γ : w473129 D.n) : v930430 D γ = (L.w656176 ℝ γ).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
theorem v179057 {A B : w427199 D.n ℂ} (h : Aᵀ * w825663 D.L ℂ = w825663 D.L ℂ * B) (u v : w295602 D.n ℂ) :
    (A *ᵥ u) ⬝ᵥ w825663 D.L ℂ *ᵥ v = u ⬝ᵥ w825663 D.L ℂ *ᵥ B *ᵥ v := by rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, h, mulVec_mulVec]
theorem w221971 (w140793 : w705121 D e) (v : w295602 D.n ℂ) : e.map ofReal *ᵥ (v - e.map ofReal *ᵥ v) = 0 := by
  rw [mulVec_sub, mulVec_mulVec, ← v888293, w620167.v728589 w140793, sub_self]
theorem w105420 (w140793 : w705121 D e) (h : e.map ofReal *ᵥ ξ = 0) (p) : K.V (0, ξ) p = 0 := by
  have c := w620167.w879939 w140793
  have b : e.map ofReal *ᵥ D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = 0 := by
    rw [mulVec_mulVec, show _ * D.e2 _ = D.e2 _ * _ from (((Commute.one_left _).add_left (c _)).add_left
      ((Commute.pow_left (c _) 2).smul_left _)).symm, ← mulVec_mulVec, h, mulVec_zero]
  rw [w475575]
  generalize D.e2 (-(K.B *ᵥ p.2)) *ᵥ ξ = u at b ⊢
  rw [w804643 K (by rw [v783488.w851393.w243478, show D.w046811 D.y₀ *ᵥ u = 0 by rw [w063846.w046811, ← w620167.w082389 w140793 w350410, c.ad, ← c, ← mulVec_mulVec, b, mulVec_zero]]; simp),
    show v918804 D u = (D.v132842 D.y₀ * ad D.L ℂ u).trace from rfl, ← w620167.w440131 w140793 w350410, mul_assoc, trace_mul_comm, mul_assoc, c, ← c.ad, b, L.w611040]
  simp
include H
theorem v434556 (w140793 : w705121 D e) (hy : y ∈ D.X) {W : Submodule ℂ (w295602 D.n ℂ)} (a : ∀ γ ∈ D.w499190 3, ∀ v ∈ W, v930430 D γ *ᵥ v ∈ W)
    (b : ∀ v, D.pm y *ᵥ v ∈ W) (c : ∀ v, e.map ofReal *ᵥ v = 0 → v ∈ W) (v : w295602 D.n ℂ) : v ∈ W := by
  obtain ⟨U, -, u, u'⟩ := H.w236842 D 3 three_pos dvd_rfl
  let S : Submodule ℝ (w427199 D.n ℝ) :=
    { carrier := {A | ∀ v ∈ W, A.map ofReal *ᵥ v ∈ W}
      add_mem' := fun p q v m => by rw [Matrix.map_add _ ofReal_add, add_mulVec]; exact add_mem (p v m) (q v m)
      zero_mem' := fun v _ => by simp
      smul_mem' := fun t A p v m => by
        rw [show (t • A).map ofReal = (t : ℂ) • A.map ofReal from Matrix.ext fun _ _ => ofReal_mul _ _, smul_mulVec]; exact W.smul_mem _ (p v m) }
  have s1 : w398963 U ≤ S.comap (L.w447472 D.L ℝ) := Submodule.span_le.2 (Set.forall_mem_image.2 fun x m => by
    refine (congrArg (· ∈ S) (L.w691207 x)).mpr (Submodule.span_induction (p := fun A _ => w343542 A ∈ S) ?_ ?_ (fun A B _ _ p q => ?_)
      (fun t A _ p => ?_) (u' x m))
    · rintro _ ⟨γ, o, rfl⟩ v m
      rw [show (w343542 (w430843 γ - 1)).map ofReal = v930430 D γ - 1 from Matrix.ext fun i j => by by_cases i = j <;> simp [w343542, w430843, v930430, *], sub_mulVec, one_mulVec]
      exact sub_mem (a γ o v m) m
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_zero)).mpr S.zero_mem
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_add _ _)).mpr (S.add_mem p q)
    · exact (congrArg (· ∈ S) (Matrix.ext fun _ _ => Rat.cast_mul _ _)).mpr (S.smul_mem (t : ℝ) p))
  have s2 : ∀ Z, Z ∈ S.comap (L.w447472 D.L ℝ) := fun Z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m =>
    w323419 l (fun Z v => (Submodule.mem_dualAnnihilator l).1 m _ (by
      rw [← add_sub_cancel (e *ᵥ v) v, mulVec_add]
      refine add_mem (s1 ((Submodule.span_le (p := (w398963 U).comap (ad D.L ℝ Z).mulVecLin)).2 (fun y m => v833398 (V := w398963 U) fun t => ?_) (w140793.2 v).1))
        fun w _ => c _ ?_
      · rw [← L.w758509, ← sub_sub_sub_cancel_right _ _ D.y₀]
        exact sub_mem (u.ge (L.w421469 _ m)).2 (u.ge m).2
      · erw [← L.w108612, mulVec_mulVec, ← (w620167.w879939 w140793).ad, ← L.w801708, w620167.val w140793 (zero_mem _) (by rw [sub_zero]; exact w620167.w290879.w059037 (w140793.2 v).2 Z)]
        rw [L.w108612, L.w611040]; simp)) Z
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l m => ?_
  obtain ⟨w, h⟩ := rep l
  have t : ∀ a ∈ W, w ⬝ᵥ w825663 D.L ℂ *ᵥ a = 0 := fun a o => (h a).symm.trans ((Submodule.mem_dualAnnihilator l).1 m a o)
  have := w620167.w001567 w140793 hy I_ne_zero (W := {w | ∀ a ∈ W, w ⬝ᵥ w825663 D.L ℂ *ᵥ a = 0}) (fun Z w p a o => by
    rw [L.w519622, p _ (L.w108612 (L := D.L) Z ▸ s2 Z a o), neg_zero]) (fun w p => by
      have := v253188 fun a => (v179057 (w597808 y) w a).trans (p _ (b a))
      simpa [w063846.v132842, neg_mulVec, smul_mulVec, add_mulVec, sq, w063846.w046811, ← neg_add, ← smul_add] using this) w t
  rw [h, ← add_sub_cancel (e.map ofReal *ᵥ v) v, mulVec_add, dotProduct_add, t _ (c _ (w221971 w140793 v)), ← v179057 (w620167.w879939 w140793).w825663, this]
  simp
variable (B : w053045 3 k θ)
include B
theorem v180293 (hx : x ∈ D.X) (i : Fin r) : w608761 D (θ · i) x := w499379 H (B.2.2.1 i).1 hx
theorem v255836 (j : K.w031389 d k θ θ') (l : w859874 K k θ θ' ψ J d.y') (j₂ : K.w031389 d₂ k θ θ₂) (l₂ : w859874 K k θ θ₂ ψ₂ J₂ d₂.y') (s : d₂.σ = d.σ)
    (m : γ ∈ D.w499190 3) (e : ψ₂ d₂.y' = v089970 γ (ψ d.y')) (p : w299855 K k θ θ₂ ψ₂ J₂ d₂.y' z (v930430 D γ *ᵥ ξ)) : ∃ z', w299855 K k θ θ' ψ J d.y' z' ξ := by
  obtain ⟨_, b, -⟩ := B.1
  have w425014 := w240050.K.w818455 H.cn m
  have fγ : ∀ u ∈ D.X, D.w825404 (v930430 D γ) u ^ k ≠ 0 ∧ θ (v089970 γ u) = D.w825404 (v930430 D γ) u ^ k • θ u := fun u o =>
    ⟨pow_ne_zero _ (w964983.P.w733844 H.cn (w206181 m) o).1, funext fun i => (B.2.2.1 i).2 γ m u o⟩
  obtain ⟨β, o, e'⟩ := (b.sep _ d.ok.1 _ d₂.ok.1).1 (w704430 d.σ (w161263 (w000367 (w161263 l.v477196 (w400646.w746218 H.w648164 j)))
    (w161263 ⟨_, fγ _ l.v509008⟩ (w161263 (e ▸ l₂.v477196) (s ▸ w400646.w746218 H.w648164 j₂)))))
  obtain ⟨a, a1, a2, a3, -, -, w560602⟩ := (H.w648164 D K d).2.2.2.2.2.2.1
  obtain ⟨n, n1, w570428, w074350, w809400⟩ := w400646.w754151 (K := K) H.w040329 H.w648164 d o d.ok.1
  obtain ⟨u, u1, w780697, w991243, -, -, -, u4⟩ := (H.w648164 D K a).2.2.2.2.2.2.2.1 n (w570428.trans a3.symm)
  obtain ⟨v, v1, v2, v3, -, -, -, w490815⟩ := (H.w648164 D K u).2.2.2.2.2.2.2.1 d₂ (e'.trans (w991243.trans w074350).symm)
  have j₃ : K.w031389 v k θ' θ₂ := fun i => w490815 _ _ _ _ (u4 _ _ _ _ ((w560602 _ _ _).1 (j i)) (w400646.w317114 H.w648164 (w809400 k _ (v180293 H B (e' ▸ d₂.ok.1) i))
    (fun _ => w400646.w359074 H.cn (B.2.2.1 i) o) fun _ _ => rfl)) (j₂ i)
  obtain ⟨t, q⟩ := (H.w648164 D K v).2.2.2.2.2.2.2.2.1 (by rw [v1, u1, a1, n1, s]; exact RingEquiv.ext d.σ.apply_symm_apply)
  obtain ⟨z', rfl⟩ := (H.w648164 D K v).2.1.2 z
  rw [v2, w780697, a2, v3] at t q
  have T : Tendsto (v481252 D v.h) (𝓝[D.X] d.y') (𝓝[D.X] d₂.y') := fun O o =>
    ((H.w040329 D K _ v.ok.2.2.1 _ l.m _ t).2.1 O o).curry.self_of_nhds.mono fun _ c => (c v.ok.2.2.1).2
  obtain ⟨O, w802905, w538570⟩ := (H.w603763 D K 3 k r θ three_pos dvd_rfl B _ l₂.v509008).2.1
  refine ⟨z', fun i => ?_⟩
  filter_upwards [l.w305471 H, T.eventually l₂.e, T.eventually (p i), eventually_all.2 fun i => ((q _ _ _).1 (j₃ i)).2,
    ((q _ _ _).1 (w779534 H (j₃ i))).2, T (l₂.v054060 H w802905), l.v054060 H (w600076 w425014 l.v509008 (e ▸ w802905 :))] with y w223984 y2 w501625 w822701 w372155 w556408 w620099
  have c : θ' y = (K.lam v ^ k * J₂ (v481252 D v.h y) ^ k / D.w825404 v.h y ^ k) • θ (ψ₂ (v481252 D v.h y)) := funext fun i => (w822701 i).trans (by
    simp only [w367446, Pi.smul_apply, smul_eq_mul, y2.2]; ring)
  have n := b.model.ne _ w223984.v509008
  have h := (w223984.e.self_of_nhdsWithin w223984.m).2
  have r : ψ₂ (v481252 D v.h y) = v089970 γ (ψ y) :=
    w538570 _ w556408 _ w620099 (w161263 (w621041 (h ▸ smul_ne_zero (pow_ne_zero k w223984.n) n) c) (w161263 (w000367 w223984.v477196) ⟨_, fγ _ w223984.v509008⟩))
  rw [r, (fγ _ w223984.v509008).2, h, smul_smul] at c
  have w := ((w917653 (K := K) (k := k) (z := (0, ξ)) (eventually_mem_nhdsWithin.mono fun _ m' => (congrFun (w240050.K.w081364 γ) _).symm.trans
    (w400646.w359074 H.cn (B.2.2.1 i) m m'))).self_of_nhdsWithin w223984.v509008).symm.trans (w571910 H w425014 w223984.v509008 (v180293 H B (w425014.2 _ w223984.v509008) i))
  rw [← w636683, ← w240050.K.w081364] at w
  rw [w372155, v504839, smul_left_injective ℂ n c, w]
  simp only [w367446, Pi.smul_apply, smul_eq_mul, w501625, v504839, r, w964983.v276258]
  rw [mul_assoc, mul_div_cancel₀ _ (fγ _ w223984.v509008).1]
  ring
theorem v747052.v376620 (p : v747052 K k θ (ψ d.y') ξ d.σ) (j : K.w031389 d k θ θ') (l : w859874 K k θ θ' ψ J d.y') : ∃ z, w299855 K k θ θ' ψ J d.y' z ξ :=
  let ⟨_, _, _, _, _, a, b, c, e, q⟩ := p
  v255836 H B j l b c a (one_mem _) (e.trans (w964983.P.v834731 _).symm) (by rwa [show v930430 D 1 = 1 from L.w533388, one_mulVec])
variable (S : w780447 d.σ θ)
include S
theorem w780557 (hx : x ∈ D.X) : ∃ (c : w773707 D) (θ' : _) (ψ : _) (J : _), c.σ = d.σ ∧ K.w031389 c k θ θ' ∧ w859874 K k θ θ' ψ J c.y' ∧ ψ c.y' = x := by
  obtain ⟨y, hy, p⟩ := (S x hx).2
  obtain ⟨t, t', -⟩ := ((H.ch D).1 y hy).2 _ d.ok.1
  obtain ⟨a, a1, rfl, a3, -⟩ := (H.w648164 D K d).2.2.2.2.2.2.2.2.2 _ ((H.w109143 D).1 _ (((H.w109143 D).2.2 y hy).2.1 _ t)) y hy _ t'
  obtain ⟨c, c1, c2, -⟩ := (H.w648164 D K a).2.2.2.2.2.2.2.1 d a3.symm
  replace c1 : c.σ = d.σ := by rw [c1, a1]; rfl
  rw [← c1] at p S
  obtain ⟨_, _, _, q⟩ := w336717 (K := K) H B (mul_one k).symm three_pos dvd_rfl B S hx (c2 ▸ p)
  exact ⟨c, _, _, _, c1, q⟩
theorem w124419 (hx : x ∈ D.X) (hy : y ∈ D.X) : v747052 K k θ x ξ d.σ → v747052 K k θ y ξ d.σ := by
  refine isPreconnected_connectedComponentIn.induction₂' (fun x y => v747052 K k θ x ξ d.σ → v747052 K k θ y ξ d.σ) (fun x hx => ?_)
    (fun _ _ _ _ _ _ p q => q ∘ p) hx hy
  obtain ⟨c, θ', ψ, J, s, j, l, rfl⟩ := w780557 (K := K) H B S hx
  rw [← s] at S ⊢
  obtain ⟨⟨𝒢, -, g2, w731638⟩, -⟩ := H.w419095 D K _ _ _ B
  obtain ⟨G, w969539, w120277⟩ := w731638 _ c.ok.1
  choose G' w393090 using fun a b => (H.w309973 D K _ _ _ c.ok.1 ((H.pf D K _ _ _ B _ c.ok.1 _).2 _ (g2 G w969539) a b)).1 c rfl
  have h := fun a b => (H.it D _).2.1 _ l.m (w957165 H (w393090 a b)).2.1
  have n : ∀ᶠ x in 𝓝[D.X] c.y', (of fun a b => G' a b x).det ≠ 0 := ((continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => (h a b).1)).eventually_ne fun z => w120277 ((map_eq_zero (c.σ : ℂ →+* ℂ)).1 (by
      rw [RingHom.map_det, show (c.σ : ℂ →+* ℂ).mapMatrix _ = c.s ^ (k * G.1) • of fun a b => G' a b c.y' from Matrix.ext fun a b =>
        ((H.w648164 D K c).2.2.2.1 _ _ _ (w393090 a b)).2.2.1, det_smul]
      exact mul_eq_zero_of_right _ z))
  obtain ⟨O, o, w802905, w538570, w179563⟩ := o097893 H l.m (((l.w305471 H).and n).and ((eventually_all.2 fun i => ((H.it D _).2.1 _ l.m (w957165 H (j i)).2.1).2.1).and
    (eventually_all.2 fun a => eventually_all.2 fun b => (h a b).2.1)))
  have t : ∀ x ∈ O, ∀ y ∈ O, ∀ z, w299855 K k θ θ' ψ J x z ξ → w299855 K k θ θ' ψ J y z ξ := fun x m y m' z p i =>
    mem_of_superset (w802905 y m').2 ((H.it D _).2.2 _ _ w802905 w538570 (fun u v => ⟨w004457 H (w802905 u v).1 ((o v).2.1 i),
      (o v).1.1.w499379 (w004457 H (o v).1.1.v509008 (v180293 H B (o v).1.1.v509008 i))⟩) x m (p i))
  filter_upwards [l.w955998 (l.inj (v180293 H B hx) ((w664767 H three_pos dvd_rfl B c.ok.1).w391106 H j)) (P := fun p => ∃ u ∈ O, p.2 = K.cd (ψ u))
    (((w766462 l.m 1).eventually (w802905 _ w179563).2).mono fun p m => ⟨_, m, rfl⟩), self_mem_nhdsWithin] with x ⟨u, m, e⟩ hx
  obtain rfl : x = ψ u := (K.bij.2 x hx).2.1.symm.trans ((congrArg K.pt e).trans (K.bij.2 _ (o m).1.1.v509008).2.1)
  obtain ⟨y, hy, p⟩ := (S _ hx).2
  obtain ⟨a, a1, -, rfl, a2, -⟩ := (H.sp D K _ _ _ B c _ _ _ (fun x => of fun a b => G' a b x) _ (g2 G w969539) j w393090 w802905 w538570 w179563
    (fun x v => (o v).2) u m).2 y hy (o m).1.2 (w000367 (w161263 p (o m).1.1.v477196))
  exact ⟨fun q => (q.v376620 H B j l).elim fun z q => ⟨a, _, _, _, z, a1, a2, (o m).1.1, rfl, t _ w179563 _ m z q⟩,
    fun q => (v747052.v376620 H B (a1 ▸ q) a2 (o m).1.1).elim fun z q => ⟨c, _, _, _, z, rfl, j, l, rfl, t _ m _ w179563 z q⟩⟩
theorem all (w140793 : w705121 D e) (hy : y ∈ D.X) (hx : x ∈ D.X) (h : ∀ v, v747052 K k θ x (D.pm y *ᵥ v) d.σ) (j : K.w031389 d k θ θ')
    (l : w859874 K k θ θ' ψ J d.y') (ξ : w295602 D.n ℂ) : ∃ z, w299855 K k θ θ' ψ J d.y' z ξ := by
  have z0 : ∀ ξ, e.map ofReal *ᵥ ξ = 0 → ∃ z, w299855 K k θ θ' ψ J d.y' z ξ := fun ξ u => ⟨(0, ξ), fun i => .of_forall fun y => by
    simp only [v504839, w861256, w269440, w105420 w140793 u, map_zero, mul_zero]⟩
  refine v434556 H w140793 hy (W := .ofLinearComb {ξ | ∃ z, w299855 K k θ θ' ψ J d.y' z ξ} ⟨0, z0 0 (mulVec_zero _)⟩ ?_) (fun γ m v ⟨z, p⟩ => ?_)
    (fun v => (w124419 H B S hx l.v509008 (h v)).v376620 H B j l) z0 ξ
  · rintro u ⟨z, p⟩ v ⟨z', q⟩ a b
    have := fun f z z' y => (w503205 (K := K) (k := k) (f := f) (z := z) (z' := b • z' + 0) (y := y) H a).trans (congrArg _ (w503205 H b))
    refine ⟨a • z + (b • z' + 0), fun i => ((p i).and (q i)).mono fun y m => ?_⟩
    rw [this, v504839, show ((0, a • u + b • v) : ℂ × _) = a • (0, u) + (b • (0, v) + 0) by simp, this, m.1, m.2]
    simp only [v504839, w861256, w269440, show ∀ p, K.V 0 p = 0 from w105420 w140793 (mulVec_zero _), map_zero]
    ring
  · obtain ⟨_, _, _, _, _, a, b, c, e, q⟩ := w124419 H B S l.v509008 (v783488.w851393.w893910 (w206181 (inv_mem m)) l.v509008) ⟨d, _, _, _, z, rfl, j, l, rfl, p⟩
    exact v255836 H B j l b c a (inv_mem m) e (by rwa [mulVec_mulVec, show v930430 D _ * v930430 D _ = 1 from (L.w619373 γ).2, one_mulVec])
end

end w399838.w561525.v129527
