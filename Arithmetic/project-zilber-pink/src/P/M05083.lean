import P.M84396
import P.M48485
import P.M53171
import P.M63646
import P.M95820

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w175273.w915989
open w581521 w581521.w234091 w581521.w234091.v747052 w581521.L w581521.w063846 Matrix Module
open w810138 (w478944 w300491)
open w810138.F (v089376)
variable {D D' E : w063846} {σ : ℂ ≃+* ℂ} {T : w494702 D} {T' : w494702 D'} {P : w494702 E}

theorem w099518 (y : w281848) {α : w892880 D'.n D.n ℚ} {p p' q u v} (pa : Pair T T') (h : D.Hom D' α)
    (on : ∀ x ∈ D'.X, ∃ z ∈ D.X, w343542 α *ᵥ z = x) (w592866 : Function.Surjective α.mulVecLin) (m : T.w180751 σ p p' u)
    (m' : T'.w180751 σ (w343542 α *ᵥ p) q v) : ∃ β, D.Hom D' β ∧ v080706 v * w693447 α = w693447 β * v080706 u ∧ q = w343542 β *ᵥ p' := by
  obtain ⟨U, c, c', t⟩ := (y.w883369 D).1
  have hd : ∀ a ∈ D.w481399 U, ∀ x ∈ D'.X, w776185 D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := on x q
    exact w690136 h.1 ((c' a).1 p z s)
  obtain ⟨β, w168457, rk, li, -, z, r⟩ := v537254 y.m0 y.w095186 w763171.w966180 y.graph pa h m m' c c' t fun a p => ⟨_, w407580 m' (hd a p)⟩
  obtain ⟨-, a', -, w144888, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, w321856, -⟩ := T'.wf _ _ _ _ m'
  have w924599 : Function.Surjective β.mulVecLin := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (rk.trans (by
    rw [Matrix.rank, LinearMap.range_eq_top.2 w592866, finrank_top])))
  have e : q = w343542 β *ᵥ p' := sub_eq_zero.1 (w128633 D'.mem (w307637 fun s x => by
    rw [show _ *ᵥ x = 0 from w922871 (W := ⊥) (fun x _ => ?_) x w889875, zero_mulVec]
    obtain ⟨x, rfl⟩ := w924599 x
    obtain ⟨a, p, b, n, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have g : α *ᵥ b = β *ᵥ b := w897329 (by
      rw [← (w880908 w321856).1 (w407580 m' (hd b n)), ← w016542, mulVec_mulVec, (w394899 w144888 w321856).1 li, ← mulVec_mulVec,
        (w880908 w144888).1 (w407580 m ((c' b).1 n)), w016542])
    rw [mulVecLin_apply, mulVec_add, w969224, mulVec_add, show _ *ᵥ w729349 _ = 0 from z a p, w550753,
      sub_mulVec, show _ *ᵥ w729349 _ = 0 from w690136 w168457 ((c' b).1 n p' a'), ← g, show _ *ᵥ w729349 _ = 0 from hd b n q b', sub_zero,
      add_zero]
    exact zero_mem _))
  exact ⟨β, (r e).1, (w394899 w144888 w321856).1 li, e⟩

section
variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ} (f : Fin m → Fin n)
theorem w210884 {A B : w892880 m n R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := Matrix.toLin'.injective (LinearMap.ext h)
def w996693 : w892880 m n ℚ := Matrix.of fun i j => if f i = j then 1 else 0
theorem w132459 (φ : ℚ →+* S) (z : w295602 n S) : (w996693 f).map φ *ᵥ z = z ∘ f := funext fun i => by
  simp [w996693, mulVec, dotProduct, apply_ite φ, -eq_ratCast]
end

theorem w314679 (y : w281848) (f : Fin D.n → Fin E.n) {p p' q u v} (pa : Pair P T)
    (hb : ∀ x z, (ad E.L ℚ x *ᵥ z) ∘ f = ad D.L ℚ (x ∘ f) *ᵥ (z ∘ f)) (hX : ∀ z ∈ E.X, z ∘ f ∈ D.X)
    (on : ∀ x ∈ D.X, ∃ z ∈ E.X, z ∘ f = x) (w592866 : ∀ x : w295602 D.n ℚ, ∃ z, z ∘ f = x) (m : P.w180751 σ p p' u)
    (m' : T.w180751 σ (p ∘ f) q v) : ∃ β, E.Hom D β ∧ (∀ z, v080706 v *ᵥ (z ∘ f) = w693447 β *ᵥ v080706 u *ᵥ z) ∧ q = w343542 β *ᵥ p' := by
  have e1 : ∀ z, w996693 f *ᵥ z = z ∘ f := w132459 f (RingHom.id ℚ)
  have e2 : ∀ z, w343542 (w996693 f) *ᵥ z = z ∘ f := w132459 f (Rat.castHom ℝ)
  have w694113 : ∀ z, w693447 (w996693 f) *ᵥ z = z ∘ f := w132459 f (algebraMap ℚ w691908)
  obtain ⟨β, a, b, c⟩ := w099518 y (α := w996693 f) pa ⟨fun x => w210884 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, e1, e1, hb], fun z h => (e2 z).symm ▸ hX z h⟩
    (fun x h => (on x h).imp fun z k => ⟨k.1, (e2 z).trans k.2⟩) (fun x => (w592866 x).imp fun z k => (e1 z).trans k) m
    ((e2 p).symm ▸ m')
  exact ⟨β, a, fun z => by rw [← w694113, mulVec_mulVec, b, mulVec_mulVec], c⟩

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem w224134 {α : Type} (x : w295602 D.n α) (x' : w295602 D'.n α) : (v780494 e x x' ∘ fun a => e (.inl a)) = x := funext w556606
theorem w423553 {α : Type} (x : w295602 D.n α) (x' : w295602 D'.n α) : (v780494 e x x' ∘ fun a => e (.inr a)) = x' := funext w682564
theorem w258593 (A : w892880 D.n E.n ℚ) (B : w892880 D'.n E.n ℚ) : ∃ C : w427199 E.n ℚ, ∀ (S : Type) [CommRing S] (φ : ℚ → S) z,
    C.map φ *ᵥ z = v780494 e (A.map φ *ᵥ z) (B.map φ *ᵥ z) :=
  ⟨Matrix.of (v780494 e (R := w295602 E.n ℚ) A B), fun S _ φ z => funext fun i => by
    show (fun j => φ (v780494 e (R := w295602 E.n ℚ) A B i j)) ⬝ᵥ z = _
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact (congrArg (fun t : w295602 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (w556606 a)).trans (w556606 (e := e) (x := A.map φ *ᵥ z) a).symm
    · exact (congrArg (fun t : w295602 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (w682564 a)).trans (w682564 (e := e) (x' := B.map φ *ᵥ z) a).symm⟩

theorem v227210 (y : w281848) (h : w028215 e) (pa : Pair P T) (pa' : Pair P T') {a a' v b b' v' z u} (m : T.w180751 σ a a' v)
    (m' : T'.w180751 σ b b' v') (n : P.w180751 σ (v780494 e a b) z u) : ∃ w, P.w180751 σ (v780494 e a b) (v780494 e a' b') w := by
  have a0 := (T.wf _ _ _ _ m).1
  have w277002 := (T'.wf _ _ _ _ m').1
  obtain ⟨β₁, h1, l1, e1⟩ := w314679 y (fun a => e (.inl a)) pa (fun x z => by
      obtain ⟨c, d, rfl⟩ := w738141 e x
      obtain ⟨c', d', rfl⟩ := w738141 e z
      rw [h.1, w560952, w224134, w224134, w224134]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := w738141 e z
      rw [w224134]; exact ((h.2.1 c d).1 k).1) (fun x k => ⟨_, (h.2.1 x b).2 ⟨k, w277002⟩, w224134 _ _⟩) (fun x => ⟨_, w224134 x 0⟩) n
    ((w224134 a b).symm ▸ m)
  obtain ⟨β₂, h2, w079641, e2⟩ := w314679 y (fun a => e (.inr a)) pa' (fun x z => by
      obtain ⟨c, d, rfl⟩ := w738141 e x
      obtain ⟨c', d', rfl⟩ := w738141 e z
      rw [h.1, w560952, w423553, w423553, w423553]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := w738141 e z
      rw [w423553]; exact ((h.2.1 c d).1 k).2) (fun x k => ⟨_, (h.2.1 a x).2 ⟨a0, k⟩, w423553 _ _⟩) (fun x => ⟨_, w423553 0 x⟩) n
    ((w423553 a b).symm ▸ m')
  obtain ⟨β, st⟩ := w258593 (e := e) β₁ β₂
  have s1 : ∀ z, β *ᵥ z = v780494 e (β₁ *ᵥ z) (β₂ *ᵥ z) := st ℚ id
  have s2 : ∀ z, w343542 β *ᵥ z = v780494 e (w343542 β₁ *ᵥ z) (w343542 β₂ *ᵥ z) := st ℝ _
  have w624511 : ∀ z, w693447 β *ᵥ z = v780494 e (w693447 β₁ *ᵥ z) (w693447 β₂ *ᵥ z) := st w691908 _
  obtain ⟨u', w, n', -⟩ := (y.m0 E P σ _ _ u n).1
  obtain ⟨s, w247127, -⟩ := (y.m0 D T σ _ _ v m).1
  obtain ⟨s', w187560, -⟩ := (y.m0 D' T' σ _ _ v' m').1
  have w246440 : ∀ {v : ℕ → w427199 D.n ℤ} {v' : ℕ → w427199 D'.n ℤ}, w966720 v → w966720 v' → w966720 fun N => w283160 e (v N) (v' N) :=
    fun c c' N N' p d => w170605.2 ⟨c N N' p d, c' N N' p d⟩
  have k : w283160 e (v080706 v) (v080706 v') = w693447 β * v080706 u := w210884 fun z => by
    obtain ⟨c, d, rfl⟩ := w738141 e z
    rw [w560952, ← mulVec_mulVec, w624511, ← l1, ← w079641, w224134, w423553]
  have w456038 : v080706 (fun N => w283160 e (v N) (v' N) * u' N) = w693447 β := by rw [w001372, w462775, k, mul_assoc, w.i, mul_one]
  have w475049 : w693447 β * v080706 (fun N => u N * w283160 e (s N) (s' N)) = 1 := by
    rw [w001372, ← mul_assoc, ← k, w462775, w832040, w247127.i, w187560.i, w391132]
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun c d f => w897329 (by
    rw [← one_mulVec (w342685 c), ← one_mulVec (w342685 d), ← mul_eq_one_comm.1 w475049, ← mulVec_mulVec, ← mulVec_mulVec, w016542, w016542, f])
  have c1 := (w246440 w247127.c w187560.c).mul w.symm.c
  obtain ⟨B, rfl⟩ := w490111 c1 w456038
  obtain ⟨β', i⟩ := un.exists_left_inv
  obtain ⟨C, rfl⟩ := w490111 (w.c.mul (w246440 w247127.symm.c w187560.symm.c)) (β := β') (by
    rw [← one_mul (v080706 _), ← w035830, ← i, w700150, mul_assoc, w475049, mul_one])
  have i' : C * B = 1 := w096662 (by rw [w418333, i]; exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  let γ : w473129 E.n := ⟨B, C, mul_eq_one_comm.1 i', i'⟩
  have w168457 : E.Hom E (w277309 B) := ⟨fun x => w210884 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, s1, s1, s1, h.1, w560952, w261550 h1.1, w261550 h2.1],
    fun x k => (s2 x).symm ▸ (h.2.1 _ _).2 ⟨h1.2 x k, h2.2 x k⟩⟩
  have w986238 : v089970 γ = (w343542 (w277309 B)).mulVec := (v286093.w555126 γ).symm
  have g : γ ∈ E.w499190 3 := Subgroup.subset_closure ⟨⟨fun x => w096662 (by
      rw [w418333, w418333, w762510, w762510, w680328]; exact w168457.1 _), by
      rw [w986238]; exact (v473848 E E _ ⟨(rank_of_isUnit _ un).trans (Fintype.card_fin _), rfl, w168457⟩).1⟩,
    w917721 (w125699 ((w545402 c1 (w966720.const B)).2 (w456038.trans (w302944 B).symm) 3 three_pos)) (by
      rw [← one_mul (1 : w427199 E.n ℤ)]
      exact w587449 (w263330 (T.wf _ _ _ _ m).2.2.1 (T'.wf _ _ _ _ m').2.2.1) (P.wf _ _ _ _ n').2.2.1)⟩
  have := ((y.m0 E P σ _ _ u n).2.2.1 γ g).1
  rw [w986238, s2, ← e1, ← e2] at this
  exact ⟨_, this⟩

open w810138.w047994 in
theorem w575726 (G : w228282.w486896) {g M c 𝒯} (hg : w228282.w767388 g M c 𝒯) (w894543 : 3 ∣ M) (hσ : σ (w810138.w882505 M) = w810138.w882505 M) {τ τ' : w300491 g}
    (h : v089376 (w810138.w499241 g) (w810138.w814753 M) σ τ τ') : ∃ v, w810138.w180751 σ τ τ' v ∧ w810138.w217070 3 (v 3) 1 := by
  obtain ⟨t, v, m, k, e, hk⟩ := hg.w670872 σ τ h.1
  have M0 := hg.w441847.1
  have h2 : 0 < 2 * M ^ 2 := by positivity
  have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ k - 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    have : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero] at hn
    refine ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  have c : w810138.w217070 (2 * M ^ 2) (v (2 * M ^ 2)) 1 := by
    rw [e, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · have := d.mul_right ((1 : Matrix (Fin g) (Fin g) ℤ) i j)
      rwa [sub_mul, one_mul] at this
    all_goals simp [one_apply]
  obtain ⟨κ, w450000, V⟩ := m.val
  have p : w478944 (w810138.w814753 M t) fun i => σ (w810138.w814753 M τ i) := ⟨κ, w450000, funext fun i => by
    have := V M _ h2 dvd_rfl fun a => (i a : ℕ)
    rw [w524863 G.f.w411707 t M0 (w := fun a => (i a : ℕ)) fun a => by
      have := Finset.dvd_sum (s := Finset.univ) fun b _ => (c a b).mul_right (i b : ℕ)
      rwa [show ∑ b, _ = ((v (2 * M ^ 2) - 1) *ᵥ fun b => ((i b : ℕ) : ℤ)) a from rfl, sub_mulVec, one_mulVec] at this] at this
    simp only [Int.cast_natCast] at this
    exact this⟩
  obtain ⟨γ, u, rfl⟩ := hg.base.sep t m.tgt τ' h.2.1 (w864450 p h.2.2)
  obtain ⟨ε, c1, c2⟩ := w739925 G.f.w586532 γ (hg.base.w602365 γ u)
  have d3 : 3 ∣ 2 * M ^ 2 := (w894543.pow two_ne_zero).mul_left 2
  refine ⟨_, c2 t m.tgt ▸ w813195 G.w149037 m ε (.inl (w628060 (hg.w441847.2.1.mul_left 2) c1)), ?_⟩
  rw [← one_mul (1 : w810138.v460876 g ℤ)]
  exact w904567 (w628060 (w894543.mul_left 2) c1) (w944662 (m.w555095 3 _ h2 d3) (w628060 d3 c))

theorem w443035 (a : w481439) (y : w281848) (S : w911996) : w074711 S := by
  refine fun g => w228282.w143928.mono (a.b.w043067 g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 w894543 B => ?_
  obtain ⟨w925231, al⟩ := (S.C B.D).base M M0 w894543
  obtain ⟨w183258, z0, w085608⟩ := v418731 (w228282.w556295.1 (w228282.w005768 M0)) al
  obtain ⟨ζ, z, f⟩ := v418731 z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := w085608 σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.w094850 g r M M0 hg.w670872 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 w894543 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := w469259 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := w523322 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.v164908 h.2.1.1) (w925231.model.ne _ h.2.1.2)
    (w864450 (w203803 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, w731638, e'⟩ := (w925231.sep p c2.2.1 _ h.2.1.2).1 h2
  have w110838 : ∀ T ∈ w228282.w982834 g r, w810138.w814753 M (w228282.v918804 T) = fun k => w228282.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have w731930 : w228282.v918804 w = w228282.v918804 T := by
    rw [(((a.l.w556812 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [w228282.v918804, w228282.v394629]
  obtain ⟨v, m1, w915672⟩ := w575726 a.G hg w894543 s1 (τ := w228282.v918804 x.1) (τ' := w228282.v918804 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine w864450 (y := w810138.w814753 M (w228282.v918804 T)) ?_ ?_
    · rw [w110838 _ hx.1, w110838 _ c1.2.1]; exact w399228 _ c1.2.2
    · rw [← w731930, w110838 _ g2.1, w110838 _ h.2.1.1, e]; exact w399228 _ ((((a.b.w860498 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨w879484, t1, t2⟩ := y.w606828 g _ _ _ B.w979631
  obtain ⟨u1, w066881, -⟩ := t2 σ _ _ v m1 w915672
  obtain ⟨z', w780697, w258653, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.v687841 x) (w105584 hx)
  have w743280 := ((y.m0 _ (w964141 (S.C B.D)) σ _ _ u m).2.2.1 δ (w912113 w894543 w731638)).1
  rw [← e'] at w743280
  exact v227210 y B.w938532 (P := w964141 (S.C B.E)) (y.w603763 g _ _ _ B.w979631 w879484 t1 _ _) (y.pc _ _ _ (S.C B.D)) w066881 w743280 w258653
end w175273.w915989
