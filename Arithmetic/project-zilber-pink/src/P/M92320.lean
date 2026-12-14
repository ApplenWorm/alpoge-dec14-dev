import P.M44305
import P.M31999
import P.M59506

set_option autoImplicit false
noncomputable section
namespace w837530.P
open w810138 w228282 MvPolynomial w056784 w056784.P w175273 w175273.w014075
open w299695 (w524132 E Le)
open w228282.w642562 (w870640 ht w022064 v019152)
open w399838 (w265480 w733626 v023688 w123946)
attribute [local irreducible] w299695.E
variable {R : ℕ}

structure w342987 (R : ℕ) where
  (S S' : w014075)
  w287700 : S.v667774 S'
  p : S.A
  q : S'.A
  (m m' : ℕ)
  𝒢 : Set (MvPolynomial (Fin m ⊕ S.κ) ℤ)
  a : Fin m' → ℂ
  e₁ : Fin m → Fin m'
  e₃ : Fin m'
  i : S.κ
  i' : S'.κ
  G : w486896
  k : w582045
  pos : 1 ≤ R
  pr : w682678 w287700 (a e₃) R
  h𝒢 : w294455 R 𝒢
  w837989 : w287700.R p q
  full : S'.sd q + w287700.lam ≤ S.sd p
  alg : ∀ i, a i ∈ F.w340002
  mem : p ∈ v996760 S.X S.θ 𝒢 (a ∘ e₁)
  w887069 : ¬ F.v383889 S.X S.θ S.sp (v996760 S.X S.θ 𝒢 (a ∘ e₁)) p
  ne : S.θ p i ≠ 0 ∧ S'.θ q i' ≠ 0

namespace w342987
variable (s : w342987 R)
def y : s.S.κ → ℂ := F.v343061 s.S.θ s.i s.p
def y' : s.S'.κ → ℂ := F.v343061 s.S'.θ s.i' s.q

theorem v537254 {T T'} (h : s.w287700.R T T') (v : T ∈ v996760 s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁)) (lo : s.p ∈ s.S.v714144 F.w340002 T)
    (sd : s.S'.sd T' ≤ s.S'.sd s.q + s.S'.w627172 T') : s.S.w627172 T = 0 ∧ s.S'.w627172 T' = 0 := by
  obtain ⟨a1, a2, a3, w560602, -⟩ := s.w287700.mem _ _ h
  have r1 : s.S'.w627172 T' ≤ s.S.w627172 T := w604793 s.k.hRK (s.S.model.ne _ a1) (s.S'.model.ne _ a2) a3
  have e : s.S.w293545 (s.S.v714144 F.w340002 T) = s.S.w627172 T := w368709 s.G s.k a1
  suffices z : s.S.w627172 T = 0 from ⟨z, by omega⟩
  by_contra z
  refine s.w887069 ⟨_, w653150 s.G a1, lo, w540491 ((w731071 _ s.S.θ s.h𝒢 le_rfl (a := s.a ∘ s.e₁) fun i => s.alg _).v417229 subset_rfl) v,
    e.ge.trans' (Nat.one_le_iff_ne_zero.2 z), fun τ hτ => (w272716 s.G s.k a1 hτ).1.trans ?_⟩
  have := s.full
  show _ ≤ s.S.sd s.p + s.S.w293545 (s.S.v714144 F.w340002 T)
  omega

theorem gen {σ : Type} [Fintype σ] {S : σ → ℂ} {I : Ideal (MvPolynomial σ ℂ)} (hI : w688599 R S I) (ia : Fin s.m' → σ) (w761905 : s.S.κ → σ)
    (w367603 : s.S'.κ → σ) (ha : S ∘ ia = s.a) (hy : S ∘ w761905 = s.y) (hy' : S ∘ w367603 = s.y') (w220534 : ∀ i, X (ia i) - C (s.a i) ∈ I) :
    ∃ (ξ : σ → ℂ) (T : _) (T' : _), (∀ P ∈ I, eval ξ P = 0) ∧ (∀ P, Over F.w340002 P → eval ξ P = 0 → P ∈ I) ∧ s.w287700.R T T' ∧
      T ∈ v996760 s.S.X s.S.θ s.𝒢 (s.a ∘ s.e₁) ∧ s.p ∈ s.S.v714144 F.w340002 T ∧ w478944 (s.S.θ T) (ξ ∘ w761905) ∧ w478944 (s.S'.θ T') (ξ ∘ w367603) ∧
      ξ (w761905 s.i) = 1 ∧ ξ (w367603 s.i') = 1 := by
  obtain ⟨ξ, z, w902116⟩ := s.G.f.w514454 σ I F.w340002 hI.1 w178316
  replace z : ∀ P ∈ I, eval ξ P = 0 := fun P h => (mem_zeroLocus_iff.1 z P h :)
  have rel : ∀ f : MvPolynomial σ ℤ, w250134.w418758 f R (2 ^ R) → aeval S f = 0 → aeval ξ f = 0 := fun f a b =>
    (w817769 ξ f).symm.trans (z _ (hI.2.2 f a b))
  have ne : ∀ i, S i ≠ 0 → ξ i ≠ 0 := fun i h k =>
    h ((eval_X i).symm.trans (hI.2.1 _ (w902116 _ (w701656 _ i) ((eval_X i).trans k))))
  have w986238 : ξ ∘ ia = s.a := funext fun i => by simpa [sub_eq_zero] using z _ (w220534 i)
  have w862949 : w478944 (s.S.θ s.p) (S ∘ w761905) := by rw [hy]; exact w849590 s.ne.1
  have ev : ∀ (t : σ → ℂ) (f : MvPolynomial (Unit ⊕ s.S.κ ⊕ s.S'.κ) ℤ), aeval t (rename (Sum.elim (fun _ => ia s.e₃) (Sum.elim w761905 w367603)) f) =
      aeval (Sum.elim (fun _ => (t ∘ ia) s.e₃) (Sum.elim (t ∘ w761905) (t ∘ w367603))) f := fun t f => by
    rw [aeval_rename, Sum.comp_elim, Sum.comp_elim]; rfl
  obtain ⟨T, T', r, w087246, w105579⟩ := s.pr _ _ (S ∘ w761905) (S ∘ w367603) (ξ ∘ w761905) (ξ ∘ w367603) s.w837989 w862949 (by rw [hy']; exact w849590 s.ne.2)
    (fun f a b => by rw [← w986238, ← ev]; exact rel _ (w807417 a _) (by rwa [ev, ha])) (fun _ => ne _) fun _ => ne _
  have one : ∀ j, S j = 1 → 1 ≤ R → ξ j = 1 := fun j e l => by
    simpa [sub_eq_zero] using rel (X j - monomial 0 1) (((w250134.w418758.X j).v121055 ((w229669 0).mono (by simp) le_rfl)).mono l (by
      have := le_self_pow₀ (one_le_two (α := ℝ)) (show R ≠ 0 by omega)
      linarith)) (by simp [e])
  refine ⟨ξ, T, T', z, w902116, r, ⟨(s.w287700.mem _ _ r).1, fun P hP => ?_⟩, ⟨s.mem.1, ?_⟩, w087246, w105579,
    one _ ((congrFun hy _).trans (div_self s.ne.1)) s.pos, one _ ((congrFun hy' _).trans (div_self s.ne.2)) s.pos⟩
  · obtain ⟨w603763, k, hk⟩ := s.h𝒢 P hP
    have ev : ∀ t : σ → ℂ, aeval t (rename (Sum.elim (ia ∘ s.e₁) w761905) P) =
        aeval (Sum.elim ((t ∘ ia) ∘ s.e₁) (t ∘ w761905)) P := fun t => by
      rw [aeval_rename, Sum.comp_elim]
      rfl
    rw [← w269512 _ hk w087246, ← w986238, ← ev]
    refine rel _ (w807417 w603763 _) ?_
    rw [ev, ha, w269512 _ hk w862949]
    exact s.mem.2 P hP
  · rintro _ ⟨k, P, hk, o, rfl⟩ h
    have := hI.2.1 _ (w902116 _ (w399633 o w761905) (by rw [eval_rename, w312548 hk w087246]; exact h))
    rwa [eval_rename, w312548 hk w862949] at this

theorem w477336 {κ : Type} {x y : κ → ℂ} (h : w478944 x y) {i : κ} (e : y i = 1) (k : ∀ c j, x j / x c ∈ F.w340002) (j : κ) : y j ∈ F.w340002 := by
  have := congrFun (w175206 h) (j, i)
  rw [← div_one (y j), ← e]
  exact this.symm.subst (motive := (· ∈ F.w340002)) (k i j)

theorem w178382 {I} (hI : w688599 R (Sum.elim (Sum.elim s.a s.y') s.y) I) (w220534 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y' i) ∈ I) (j : s.S.κ) :
    X (.inr j) - C (s.y j) ∈ I := by
  obtain ⟨ξ, T, T', z, w902116, a1, w560602, w531508, w142267, w955566, o, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => w220534 (.inl i)
  obtain ⟨w747348, w583709, -⟩ := s.w287700.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y' from funext fun i => by simpa [sub_eq_zero] using z _ (w220534 (.inr i))] at w955566
  have k := (s.v537254 a1 w560602 w531508 (le_add_right (w272716 s.G s.k (s.w287700.mem _ _ s.w837989).2.1 ⟨w583709, by
    rintro _ ⟨k, P, hk, -, rfl⟩ h
    exact (w312548 hk w955566).1 ((w312548 hk (w849590 s.ne.2)).2 h)⟩).1)).1
  exact w056784.P.w342987.w524655 hI w902116 (j := .inr j) (w477336 w142267 o ((w918285 s.k.hRK (s.S.model.ne _ w747348)).1 k) j)

theorem w029459 (w680947 : ∀ j, s.y j ∈ F.w340002) {I} (hI : w688599 R (Sum.elim (Sum.elim s.a s.y) s.y') I)
    (w220534 : ∀ i, X (.inl i) - C (Sum.elim s.a s.y i) ∈ I) (j : s.S'.κ) : X (.inr j) - C (s.y' j) ∈ I := by
  obtain ⟨ξ, T, T', z, w902116, a1, -, -, w142267, w955566, -, o⟩ := s.gen hI (fun i => .inl (.inl i)) (fun i => .inl (.inr i)) .inr
    rfl rfl rfl fun i => w220534 (.inl i)
  obtain ⟨w747348, w583709, w462446, -⟩ := s.w287700.mem _ _ a1
  rw [show (ξ ∘ fun i => .inl (.inr i)) = s.y from funext fun i => by simpa [sub_eq_zero] using z _ (w220534 (.inr i))] at w142267
  have k := w604793 s.k.hRK (s.S.model.ne _ w747348) (s.S'.model.ne _ w583709) w462446
  rw [(w918285 s.k.hRK (s.S.model.ne _ w747348)).2 fun c i => (congrFun (w175206 w142267) (i, c)).subst
    (motive := (· ∈ F.w340002)) (div_mem (w680947 i) (w680947 c)), Nat.le_zero, w918285 s.k.hRK (s.S'.model.ne _ w583709)] at k
  exact w056784.P.w342987.w524655 hI w902116 (j := .inr j) (w477336 w955566 o k j)

def v919740 (R' : ℕ) : Set (MvPolynomial (Fin s.m' ⊕ s.S'.κ) ℤ) := {P | (w250134.w418758 P R' (2 ^ R') ∧
  ∃ k : ℕ, P.IsWeightedHomogeneous (wt _ _) k) ∧ aeval (Sum.elim s.a (s.S'.θ s.q)) P = 0}

theorem lift (w113447 : w697402) (hR : w524132 R) (c1 : Fintype.card (Fin s.m' ⊕ s.S'.κ) ≤ R) (c2 : Fintype.card s.S.κ ≤ R) :
    ¬ F.v383889 s.S'.X s.S'.θ s.S'.sp (v996760 s.S'.X s.S'.θ (s.v919740 (E 3 R)) s.a) s.q := by
  rintro ⟨W, w247127, w187560, w850106, w392929, w705478⟩
  obtain ⟨pr, hz, -⟩ := ((s.G.f.w227671 _ _ _ s.S'.θ s.S'.𝒯 s.S'.model).2 s.i').1 W w247127 ⟨_, w187560, s.ne.2⟩
  have w845128 : ∀ P, P ∈ F.w255389 s.S'.θ s.i' W ↔ ∀ τ ∈ W, s.S'.θ τ s.i' ≠ 0 → eval (F.v343061 s.S'.θ s.i' τ) P = 0 := fun P =>
    ⟨fun h τ a b => (mem_vanishingIdeal_iff.1 h _ ⟨τ, ⟨a, b⟩, rfl⟩ :),
      fun h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, ⟨a, b⟩, rfl⟩; exact h τ a b)⟩
  obtain ⟨I, hI, w807418⟩ := w113447 _ _ R hR c1 c2 (Sum.elim s.a s.y') s.y
    ((F.w255389 s.S'.θ s.i' W).comap (w743629 s.a)) ⟨Ideal.comap_isPrime _ _, fun P h =>
      (w769850 _ _ P).symm.trans ((w845128 _).1 (Ideal.mem_comap.1 h) _ w187560 s.ne.2),
      fun f a b => Ideal.mem_comap.2 <| (w845128 _).2 fun τ t1 t2 => by
        obtain ⟨P, p1, p2, w042049⟩ := w386859 w250134.w172155.v638756 a s.i'
        have w533252 : Le 0 (E 2 R) (E 2 R) := Le.v570375 le_rfl
        rw [w769850, w817769, ← w042049 _ _ (div_self t2), w269512 _ p2 (w849590 t2)]
        refine (w850106 t1).2 P ⟨⟨p1.mono (w299695.v791119 hR (w533252.add w533252).mono) ?_, _, p2⟩, ?_⟩
        · refine (Nat.cast_le.2 (le_trans (w299695.v791119 (k := 2) hR (Le.mono (j := 5) ?_))
            Nat.lt_two_pow_self.le)).trans_eq (by push_cast; rfl)
          exact Le.mul (Le.add (Le.v570375 le_rfl) Le.v952775) (Le.mul (Le.pow (w533252.add Le.v952775) (Le.v570375 (w299695.w718892 2 c1)))
            (Le.pow Le.v952775 (Le.v570375 le_rfl)))
        · rw [← w269512 _ p2 (w849590 s.ne.2), w042049 _ _ (div_self s.ne.2)]
          exact b⟩
  obtain ⟨ξ, T, T', z, w902116, a1, w560602, w531508, -, w955566, -⟩ := s.gen hI (fun i => .inl (.inl i)) .inr (fun i => .inl (.inr i))
    rfl rfl rfl fun i => by
      have := (w807418 (X (.inl i) - C (s.a i))).2 (by simp [Ideal.mem_comap, w743629])
      rwa [map_sub, rename_X, rename_C] at this
  have a2 := (s.w287700.mem _ _ a1).2.1
  have up : ∀ Q, rename (fun i => Sum.inl (Sum.inr i)) Q ∈ I ↔ Q ∈ F.w255389 s.S'.θ s.i' W := fun Q => by
    have := w807418 (rename Sum.inr Q)
    rw [rename_rename, Ideal.mem_comap, w743629, bind₁_rename, Sum.elim_comp_inr, bind₁_X_left] at this
    exact this
  have m1 : T' ∈ W := hz.subset ⟨a2, fun Q hQ k hk => (w312548 hk w955566).1 (by rw [← eval_rename]; exact z _ ((up Q).2 hQ))⟩
  have w066881 : s.S'.w293545 W ≤ s.S'.w627172 T' := (mono (W' := s.S'.v714144 F.w340002 T') s.G fun τ t => ⟨(hz.superset t).1, by
    rintro _ ⟨k, Q, hk, o, rfl⟩ h
    exact (hz.superset t).2 Q ((up Q).1 (w902116 _ (w399633 o _) (by
      rw [eval_rename]; exact (w312548 hk w955566).2 h))) k hk⟩).trans (w368709 (K := F.w340002) s.G s.k a2).le
  have := (s.v537254 a1 w560602 w531508 ((w705478 T' m1).trans (Nat.add_le_add_left w066881 _))).2
  exact absurd (w392929.trans w066881) (by omega)
end w342987

theorem v325187 (G : w486896) (S : w014075) {μ : ℕ} {𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ)} (h : w294455 R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ}
    (s1 : ∀ i, σ (a i) = a i) (s2 : σ S.ζ = S.ζ) {p p'} (c : F.v089376 S.X S.θ σ p p') (m : p ∈ v996760 S.X S.θ 𝒢 a)
    (w887069 : ¬ F.v383889 S.X S.θ S.sp (v996760 S.X S.θ 𝒢 a) p) : S.sd p' = S.sd p ∧ p' ∈ v996760 S.X S.θ 𝒢 a ∧
      ¬ F.v383889 S.X S.θ S.sp (v996760 S.X S.θ 𝒢 a) p' ∧ w022064 (S.θ p') = fun i => σ (w022064 (S.θ p) i) := by
  obtain ⟨w630743, w367541⟩ := ((G.f.w913482 _ _ _ S.θ S.𝒯 _ _ _ _ S.model S.spec).2.2 σ s2).2 p p' c
  obtain ⟨w030712, w437510⟩ := (w367541 ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((w731071 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).v417229 subset_rfl)
  exact ⟨w630743, w030712.1 m, fun k => w887069 (w437510 k), (w175206 c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem v749107 (G₀ : w486896) (k₀ : w582045) (h0 : v019152) (w113447 : w697402) (iso : w007594) (w869194 : w132427) : v441779 := by
  rintro Φ S R g w641148 cn ⟨J, S', w287700, G, n, z, st, w513829⟩ μ hμ 𝒢 h𝒢 a d t t' p hp ar w376235 w887069
  obtain ⟨-, ha, t0⟩ := w273801 h0 ar
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w468464 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have cl : ∀ s j b p p', R < n j + s → z j ≤ b → R ≤ b → G j p p' → p ∈ v996760 S.X S.θ 𝒢 a → v593690 (Sum.elim a (w022064 (S.θ p))) d →
      ¬ F.v383889 S.X S.θ S.sp (v996760 S.X S.θ 𝒢 a) p → w448691 (w022064 (S.θ p)) ((d + t + 2) ^ Φ^[s * 7] b) := fun s => by
    induction s with
    | zero => exact fun j _ _ _ h => absurd (w513829 j).1 (not_le.2 h)
    | succ s ih =>
    intro j b₀ p q lt w965372 w494532 gj hp dg w887069
    obtain ⟨-, w414245, w057762, w365333, g1, g2, w731638⟩ := w513829 j
    have w277002 : w524132 b₀ := le_trans w641148 w494532
    obtain ⟨ρ, r1, r2, w080042⟩ := w869194 b₀ w277002
    obtain ⟨b, hb⟩ : ∃ b, b = w399838.A 20 b₀ := ⟨_, rfl⟩
    have lb : b₀ ≤ b := (w599283 (m := 0) (by norm_num) b₀).trans hb.ge
    have ub : b ≤ Φ^[3] b₀ := (hb.le.trans (w599283 (by norm_num) b₀)).trans (w283641 g 3 b₀)
    replace w080042 := w080042 S _ (w287700 j) (cn.1.trans w494532) (w414245.1.trans w965372) fun w x w' x' e => w057762 w x w' x' fun P Q u v =>
      e P Q ⟨u.1.trans w965372, fun m => w802943 (u.2 m) w965372⟩ ⟨v.1.trans w965372, fun m => w802943 (v.2 m) w965372⟩
    rw [← hb] at r1 w080042
    have w128421 := w277002.mono lb
    obtain ⟨U, hU⟩ : ∃ U, U = Φ^[5] b₀ := ⟨_, rfl⟩
    have w425992 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (h.trans ((w029068 g w128421 ub).trans (w805401 g (by norm_num) _))).trans_eq hU.symm
    have w441057 : Φ (E 3 (E 1 b)) ≤ U := (w922984 g ((w299695.w579519 3 1 b).le.trans (w029068 g w128421 ub))).trans_eq hU.symm
    have w091210 : b ≤ U := w425992 (w299695.w633640 _ _)
    have w466077 : (b : ℝ) ≤ U := Nat.cast_le.2 w091210
    have w395157 := w128421.mono w091210
    have w780697 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) w395157
    obtain ⟨w288486, w468430, -⟩ := w273801 h0 r1
    obtain ⟨w837989, full⟩ := g1 _ _ gj
    have w388578 := ((w287700 j).mem _ _ w837989).2.1
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (S.model.ne _ hp.1)
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 ((S' j).model.ne _ w388578)
    have w533252 : Le 0 b b := Le.v570375 le_rfl
    have w810668 : 4 * b ≤ E 1 b := w299695.w938564 w128421 (Le.mul Le.v952775 w533252).mono
    have w378627 : 65536 ≤ b := w128421
    have n0 := cn.1
    have w894717 := w414245.1
    have w511153 : ∀ P : ℂ → Prop, (∀ i, P (a i)) → P ρ → ∀ i, P ((Fin.cons ρ a : Fin (μ + 1) → ℂ) i) := fun P h1 h2 i => Fin.cases h2 h1 i
    let T : w342987 (E 1 b) :=
      { S := S, S' := S' j, w287700 := w287700 j, p := p, q := q, m := μ, m' := μ + 1, 𝒢 := 𝒢, a := Fin.cons ρ a, e₁ := Fin.succ, e₃ := 0, i := i, i' := i'
        G := G₀, k := k₀, pos := by omega
        pr := fun p p' u u' x x' v1 v2 v3 w490815 => w080042 p p' u u' x x' v1 v2 v3 fun f w => w490815 f (w095371 w (by omega) (by omega))
        h𝒢 := fun P h => ⟨w095371 (h𝒢 P h).1 (by omega) (by omega), (h𝒢 P h).2⟩
        w837989 := w837989, full := full, alg := w511153 (· ∈ F.w340002) (fun j => dg.v784864 (.inl j)) (w288486.v784864 ()), mem := hp, w887069 := w887069, ne := ⟨hi, hi'⟩ }
    have w595790 := w128421.E 1
    have c1 : Fintype.card (Fin (μ + 1) ⊕ S.κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have c2 : Fintype.card (Fin (μ + 1) ⊕ (S' j).κ) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin]; omega
    have w915672 : Fintype.card S.κ ≤ E 1 b := by omega
    have w905775 : Fintype.card (S' j).κ ≤ E 1 b := by omega
    have D1 : v593690 (Sum.elim T.a T.y) (d * b) := (dg.elim w288486).v376620 le_rfl fun k h => by
      rintro (j | j)
      exacts [w511153 (· ∈ k) (fun j => h (.inl (.inl j))) (h (.inr ())) j, h (.inl (.inr (j, i)))]
    have w574061 : E 4 (E 1 b) = E 5 b := w299695.w579519 4 1 b
    have D2 : v593690 (Sum.elim T.a T.y') (U * d) := (w273801 h0 (iso _ _ _ _ w595790 c1 w905775 w905775 (Sum.elim T.a T.y) T.y' id _ _ (w375327 h0 D1)
      fun I hI w220534 j => T.w029459 (fun j => D1.v784864 (.inr j)) hI w220534 j)).1.v376620 (by
        have : E 5 b * b ≤ U := w425992 (w299695.v791119 w128421 (Le.mono (j := 1) (Le.mul (Le.v570375 le_rfl) (Le.v570375 (w299695.w633640 5 b)))))
        rw [w574061]
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
      rintro (j | j)
      exacts [h (.inl (.inl j)), h (.inr j)]
    have H1 : w448691 T.a (t + b) := w511153 (v674267 · ≤ t + b) (fun j => (ha j).trans (by linarith [Nat.cast_nonneg (α := ℝ) b]))
      ((w468430 ()).trans (by linarith))
    have w033410 : v593690 (Sum.elim T.a (w022064 ((S' j).θ q))) (U * d) := D2.v376620 le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (w175206 (w849590 hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2)))
    have w111714 : z j ≤ E 3 (E 1 b) := w299695.w718892 3 (by omega)
    have w810407 : ((E 1 b * b + 2 : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (w425992 (w299695.up (w299695.v791119 (k := 1) w128421
      (Le.mono (j := 2) (Le.add (Le.mul (Le.v570375 le_rfl) (Le.v570375 (w299695.w633640 1 b))) Le.v952775)))))
    have w094317 : ((E 1 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (w425992 (w299695.up le_rfl))
    rw [add_mul, one_mul, Function.iterate_add_apply]
    rcases w365333 _ w111714 (μ + 1) (w299695.w718892 3 (by omega)) (T.v919740 _) (fun _ h => h.1) T.a (U * d) (E 1 b * (t + b)) _ q ⟨w388578, fun _ h => h.2⟩
      (w786984 h0 (D2.v376620 le_rfl fun k h i => h (.inl i)) H1 (by positivity) (by rw [Fintype.card_fin]; show μ + 1 ≤ _; omega)) (w375327 h0 w033410)
      (T.lift w113447 w595790 c2 w915672) with h | ⟨σ, q₁, s1, w391106, id⟩
    · have H2 := (w273801 h0 h).2.1
      have w : (((U * d : ℕ) : ℝ) + E 1 b * (t + b) + 2) ^ Φ (E 3 (E 1 b)) ≤ (U * (d + t + 2)) ^ U :=
        w857491 w395157 w468464 (by positivity) (by push_cast at w810407 ⊢; nlinarith) w441057
      have w478572 : w448691 (Sum.elim T.a T.y') ((U * (d + t + 2)) ^ U) := by
        rintro (j | j)
        exacts [(H2 (.inl j)).trans w, (H2 (.inr (j, i'))).trans w]
      obtain ⟨w971503, w643057, -⟩ := w273801 h0 (iso _ _ _ _ w595790 c2 w915672 w915672 (Sum.elim T.a T.y') T.y id _ _
        (w786984 h0 D2 w478572 (by positivity) (w425992 (w299695.up c2))) fun I hI w220534 j => T.w178382 hI w220534 j)
      have w101995 := w764603 h0 (x := T.y) (w971503.v376620 le_rfl fun k h j => h (.inr j)) fun j => w643057 (.inr j)
      rw [show w022064 T.y = _ from w175206 (w849590 hi), w574061] at w101995
      have w727708 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (w425992 (w299695.up le_rfl))
      exact fun j => (v952775 w395157 w468464 ((w101995 j).trans (by gcongr))).trans (pow_le_pow_right₀ (by linarith)
        (((w029068 g w395157 hU.le).trans (w805401 (n := 7) g (by norm_num) _)).trans (w805401 (m := 0) g (Nat.zero_le _) _)))
    · have fx := r2 σ (s1 0)
      have w395471 := fx _ (w802943 cn.2.1 w494532)
      obtain ⟨p₁, c, -⟩ := S.spec.w670872 σ w395471 p hp.1
      obtain ⟨-, w367541, w030712, w068608⟩ := v325187 G₀ S h𝒢 (fun i => s1 i.succ) w395471 c hp w887069
      obtain ⟨j', q', l1, w079641, w166225⟩ := w731638 _ (w111714.trans (w576097 g _).le) _ _ (g2 σ (fun x u => fx x (w802943 u w965372)) _ _ _ _ gj c w391106) id
      have := ih j' (Φ^[7] b₀) p₁ q' (by omega) (w079641.trans ((w922984 g (w441057.trans hU.le)).trans (w805401 g (by norm_num) _)))
        (w494532.trans (w805401 (m := 0) (n := 7) g (by norm_num) _)) w166225 w367541 ((dg.map σ).v376620 le_rfl fun k h => by
          rintro (i | i)
          · have : σ (a i) ∈ k := h (.inl i)
            rwa [show σ (a i) = a i from s1 i.succ] at this
          · rw [w068608]; exact h (.inr i)) w030712
      rw [w068608] at this
      exact fun j => (w085725 h0 σ _).ge.trans (this j)
  obtain ⟨j, q, w617143, w020316⟩ := st p hp.1
  have dg := (w273801 h0 w376235).1
  have hb := cl (R + 1) j R p q (by omega) w617143 le_rfl w020316 hp dg w887069
  obtain ⟨U, hU⟩ : ∃ U, U = Φ^[(R + 1) * 7] R := ⟨_, rfl⟩
  rw [← hU] at hb
  have w094317 : E 1 R ≤ U := ((w029068 (m := 0) g w641148 le_rfl).trans (w805401 g (by omega) _)).trans hU.ge
  have w395157 : w524132 U := (w299695.w524132.E w641148 1).mono w094317
  have u1 : (1 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) w395157
  have w := fun e (h : e ≤ U) => w857491 w395157 w468464 (by linarith) (le_mul_of_one_le_left (by linarith) u1) h
  obtain ⟨k, w086941, y, w223984, y2, w501625⟩ := w786984 h0 (U := U) (t := (U * (d + t + 2)) ^ U) dg (by
      rintro (i | i)
      · exact (ha i).trans (le_trans (by rw [pow_one]; linarith) (w 1 (by exact_mod_cast u1)))
      · exact (hb i).trans (w U le_rfl)) (by positivity) (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod]
      exact (w299695.w938564 w641148 (Le.mono (j := 2) (Le.add (Le.v570375 hμ) (Le.mul (Le.v570375 cn.1) (Le.v570375 cn.1))))).trans w094317)
  exact ⟨k, w086941, y, w223984, y2, (w351694 w395157 w468464 w501625).trans (pow_le_pow_right₀ (by linarith) ((w029068 g w395157 hU.le).trans (w324098 g (by omega))))⟩
theorem w594207 {z : ℂ} (h : w123946 R z) : v593690 (fun _ : Unit => z) R := by
  obtain ⟨P, a, b, -, c⟩ := h
  have p0 : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 a
  have p1 : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := by rwa [Polynomial.aeval_map_algebraMap]
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, p0, p1⟩
  have := IntermediateField.adjoin.finiteDimensional i
  exact ⟨IntermediateField.adjoin ℚ {z}, ⟨⟩, (IntermediateField.adjoin.finrank i).le.trans ((Polynomial.natDegree_le_natDegree
    (minpoly.degree_le_of_ne_zero ℚ z p0 p1)).trans (Polynomial.natDegree_map_le.trans b)), fun _ => IntermediateField.mem_adjoin_simple_self ℚ z⟩

theorem w764469 (G₀ : w486896) (h0 : v019152) : w837530.w848255 := by
  intro Φ S R U g w641148 w175992 cn htp w593147 w059429 μ hμ 𝒢 h𝒢 a d t ar p hp w916867 w887069
  classical
  obtain ⟨a1, -, t0⟩ := w273801 h0 ar
  obtain ⟨k, _, w456038, w475049⟩ := a1.elim (w594207 cn.2.1)
  have := w642562.w842983 k w916867
  have fin := (w642562.w295469 k _ (w642562.w471619 k (w022064 (S.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (w642562.w773707 k (w022064 (S.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : v593690 (Sum.elim a (w022064 (S.θ p))) (n * (d * R)) := ⟨_, this, (w642562.w518627
    (fun L c => (G₀.f.w464591 L c).1) k w916867 hn.ge).trans (Nat.mul_le_mul_left n w456038), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (w475049 (.inl i)), w642562.w471619 k _ i]⟩
  have w378627 : 65536 ≤ R := w641148
  have hb := (w273801 h0 (htp μ hμ 𝒢 h𝒢 a _ t _ p hp (by
    obtain ⟨k, w086941, y, w223984, y2⟩ := ar
    exact ⟨k, w086941, y, w223984.trans ((Nat.le_mul_of_pos_right d (by omega)).trans (Nat.le_mul_of_pos_left _ n1)), y2⟩) (w375327 h0 dg) w887069)).2.1
  have w395157 : w524132 U := le_trans w641148 w175992
  have g1 := w395157.E 1
  have w780697 : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) w395157
  have mU : (R : ℝ) ≤ U := Nat.cast_le.2 w175992
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * R) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have w353704 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have w468464 : (2 : ℝ) ≤ d + t + 2 := by linarith
  have w590009 : ((n * (d * R) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have w916073 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * R))]
  have w824680 : Y ≤ n * (U * (d + t + 2)) := by
    have w747348 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right w747348 (show 0 ≤ t + 2 by linarith)]
  have w040329 : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ S.X, (w022064 (S.θ p') = fun i => σ (w022064 (S.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.w632472 (S.sp p') N := fun σ p' m e => by
    have v2 : (2 : ℝ) ≤ (E 1 U : ℕ) := by exact_mod_cast le_trans (by norm_num) g1
    have w := w857491 g1 w916073 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) (w299695.w633640 1 U)
    have w247127 := w857491 (y := Y) (e := 1) g1 w916073 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) g1)
    obtain ⟨N, w747348, w583709⟩ := w593147 p' m _ _ (w786984 h0 (U := E 1 U)
      ((dg.map σ).v376620 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (w085725 h0 σ _).trans_le ((hb (.inr i)).trans w)) (by positivity) (by
        rw [Fintype.card_prod]
        exact w299695.w938564 w395157 (Le.mono (j := 1) (Le.mul (Le.v570375 (cn.1.trans w175992)) (Le.v570375 (cn.1.trans w175992))))))
    refine ⟨N, w747348.trans ?_, w583709⟩
    rw [pow_mul, ← w299695.w579519 1 1 U]
    refine pow_le_pow_left₀ (by positivity) (v952775 g1 w916073 ?_) _
    generalize ((E 1 U : ℕ) * Y) ^ E 1 U = W at w247127 ⊢
    have w187560 : W ≤ (E 1 U : ℕ) * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right v2 (show 0 ≤ (E 1 U : ℕ) * W by linarith)]
  have ch : ∀ ξ ∈ w642562.w773707 k (w022064 (S.θ p)), ∃ p', w022064 (S.θ p') = ξ ∧ S.sd p' = S.sd p ∧ p' ∈ v996760 S.X S.θ 𝒢 a ∧
      ¬ F.v383889 S.X S.θ S.sp (v996760 S.X S.θ 𝒢 a) p' ∧ ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 2 U * U) ∧ S.w632472 (S.sp p') N := by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨p', c, -⟩ := S.spec.w670872 σ (s _ (w475049 (.inr ()))) p hp.1
    obtain ⟨w630743, w367541, w030712, w437510⟩ := v325187 G₀ S h𝒢 (fun i => s _ (w475049 (.inl i))) (s _ (w475049 (.inr ()))) c hp w887069
    exact ⟨p', w437510, w630743, w367541, w030712, w040329 σ p' w367541.1 w437510⟩
  have : Nonempty S.A := ⟨p⟩
  choose! f f1 f2 w207706 w816711 w337210 using ch
  have c0 : 0 < E 2 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (w395157.E 2)) (lt_of_lt_of_le (by norm_num) w395157)
  have c1 : 2 * (E 2 U * U) ≤ E 3 U :=
    w299695.v791119 w395157 (Le.mono (j := 2) (Le.mul Le.v952775 (Le.mul (Le.v570375 le_rfl) (Le.v570375 (w299695.w633640 2 U)))))
  have w253539 : 1 ≤ Y ^ (E 2 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ Φ (E 3 U) * (⌊Y ^ (E 2 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 2 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := w059429 _ (w299695.w718892 3 w175992) _ _ (by omega) c1 (w731071 _ _ h𝒢 (w299695.w718892 3 w175992) (a := a) (K := ⊤) fun _ => trivial) (S.sd p)
      ⌊Y ^ (E 2 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, w747348, w583709⟩ := w337210 ξ x
        exact ⟨w207706 ξ x, f2 ξ x, N, Nat.le_floor w747348, w583709⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨w005195, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((w175206 e).symm.trans
          (f1 w005195 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x w005195 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 w005195 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact w816711 ξ (fin.mem_toFinset.1 x) j
  have w333840 := solve c0 w353704 (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key w824680
  obtain ⟨N, w747348, w583709⟩ := w040329 (RingEquiv.refl ℂ) p hp.1 rfl
  have w166225 := (w576097 g (E 3 U)).le
  have w611737 : w524132 (Φ (E 3 U)) := (w395157.E 3).mono w166225
  have w626083 := w611737.E 1
  have c2 : ((Φ (E 3 U) : ℕ) : ℝ) * U ≤ E 1 (Φ (E 3 U)) := by
    exact_mod_cast w299695.w938564 w611737 (Le.mono (j := 1) (Le.mul (Le.v570375 le_rfl) (Le.v570375 ((w299695.w633640 3 U).trans w166225))))
  have w915672 : Y ≤ (E 1 (Φ (E 3 U)) * (d + t + 2)) ^ 2 := (w824680.trans (mul_le_mul_of_nonneg_right w333840 (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (w351694 w626083 w468464 ?_).trans (pow_le_pow_right₀ (by linarith) ?_), w583709⟩
  · refine ((w747348.trans (pow_le_pow_left₀ (by linarith) w915672 _)).trans ((pow_mul _ _ _).ge.trans
      (w857491 w626083 w468464 (by positivity) le_rfl (w299695.w718892 1 (c1.trans w166225))))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) w626083)
  · exact (w029068 g w626083 (w029068 g w611737 (w922984 g (w029068 (m := 0) g w395157 le_rfl)))).trans (w805401 g (by norm_num) _)
end w837530.P
