import P.M24587
import P.M85025
import P.M27493
import P.M07028

set_option autoImplicit false
noncomputable section
namespace w837530.Q
open Matrix w581521 w175273 w175273.w892357 Set MvPolynomial w837530.w736679
open w228282.v542856 (w042137 w418514 w906773 w185545 w756166)
open w399838.B.w226393 (v024928 v939934)
open w399838 (w524132 A w265480 w671894)
open w810138 (w478944)
open w810138.F (w357546)
open w299695 (E)
theorem w214441 (k R : ℕ) : R ≤ A k R := w599283 (m := 0) k.zero_le R
attribute [local irreducible] w299695.E w399838.A
section
variable {n R R' : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {Γ : Subgroup (w473129 n)} {P κ : Type} [Fintype κ] {X Z : Set P} {Θ : P → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {w060384 : Set P → Prop} {σ : w295602 n ℂ → P}
theorem w465404 (fx : w299695.w409063) (w603763 : w594480) (p : μ₀ ∈ w175273.w715738 D) (a : w175273.v724242 D μ₀ Γ) (w457948 : w810138.F.v827334 X Θ 𝒯) (s0 : w810138.F.w755641 X (w357546 Θ) w060384)
    (mp : w271790 D μ₀ Γ X Θ w060384 σ) {c} (w807418 : w962158 D μ₀ Γ X Θ σ c) (up : w938593 D μ₀ Γ X Θ σ c) :
    ∀ V, w810138.F.v556251 (w175273.v202846 D.v906890 μ₀) (w175273.w382262 D.v906890 μ₀ Γ) V → w810138.F.v556251 X (w357546 Θ) (v609327 X Θ σ V) ∧
      v024928 (w175273.v202846 D.v906890 μ₀) σ (v609327 X Θ σ V) = V ∧ ∀ W, w348806 D.v906890 μ₀ Γ V W →
        ∃ W', w810138.F.w061664 X (w357546 Θ) w060384 (v609327 X Θ σ V) W' ∧ v024928 (w175273.v202846 D.v906890 μ₀) σ W' = W := by
  have no := (fx.w602140 _ _ _ _ _ w457948).1
  have hl := fun W h => (((w603763 _ D.v906890 μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ w175273.v202846 D.v906890 μ₀, w228282.v954721 (Eqv D.v906890 Γ) W ⊆ W → v024928 (w175273.v202846 D.v906890 μ₀) σ (v609327 X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, w413230.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, w906773 _⟩
  have w983981 := fun W h => key W (w042137 h) (hl W h).le
  have w766565 : v468098 D.v906890 μ₀ Γ 0 (w175273.v202846 D.v906890 μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, w175273.w733592 D.v906890 μ₀ Γ S → S ⊆ w175273.v202846 D.v906890 μ₀ ∧ v024928 (w175273.v202846 D.v906890 μ₀) σ (v609327 X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : w228282.v954721 (Eqv D.v906890 Γ) (w175273.v232593 D.v906890 μ₀ U) ⊆ w175273.v202846 D.v906890 μ₀ := fun x ⟨y, v, q⟩ => (hl _ (w672707 w766565)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := w413230.1 q
    obtain ⟨γ', u', rfl⟩ := w413230.1 q'
    exact w413230.2 ⟨γ' * γ, mul_mem u' u, (w175273.v568754.w452023 _ _ _).symm⟩
  have sc : ∀ Y, w810138.F.v556251 (w175273.v202846 D.v906890 μ₀) (w175273.w382262 D.v906890 μ₀ Γ) Y → w810138.F.v556251 X (w357546 Θ) (v609327 X Θ σ Y) := fun Y y =>
    w185545 (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ v609327 X Θ σ (w175273.v202846 D.v906890 μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := w756166 y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := w073333 f
        have k : v468098 D.v906890 μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := w666083 (w807418 _ _ k)
        have o : Y ⊆ {p ∈ w175273.v202846 D.v906890 μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨w042137 y i, by rintro _ rfl; exact f1 z i⟩
        exact (w756166 c u fun h => f2 (((w983981 _ (w672707 k)).le ⟨v, (w418514 c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (w204465 o h), g.2.2⟩
      · exact (w756166 (w666083 (w807418 _ _ w766565)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (w204465 (w042137 y) h), g.2.2⟩
  have w080424 : ∀ Z, w810138.F.v556251 X (w357546 Θ) Z → ∃ δ, v468098 D.v906890 μ₀ Γ δ (v024928 (w175273.v202846 D.v906890 μ₀) σ Z) := fun Z z =>
    (w079268 no z).elim fun _ k => ⟨_, up _ _ k⟩
  intro V v
  have i := v939934 (X := w175273.v202846 D.v906890 μ₀) (τ := σ) (w056596 := w810138.F.v556251 (w175273.v202846 D.v906890 μ₀) (w175273.w382262 D.v906890 μ₀ Γ))
    (w467740 := w175273.w733592 D.v906890 μ₀ Γ) (w389703 := w810138.F.v556251 X (w357546 Θ)) (w009807 := w060384) (S := v609327 X Θ σ (w175273.v202846 D.v906890 μ₀))
    (fun Z z => (w080424 Z z).elim fun _ => w672707) (fun Y y => ⟨_, sc Y y, w204465 (w042137 y), w983981 Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (w418514 z' (mp.mem v) t w).2 (h ⟨v, (w418514 z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.w573453.1 Y y, w204465 (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.w573453.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.w573453.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, w504903.ge (mem_connectedComponentIn p)⟩, by rw [w504903, hl _ (w672707 w766565)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.w398042 _ _ _ no).2.2.2.1 (sc V v) (w204465 (w042137 v))
  rw [w983981 V v] at i
  exact ⟨sc V v, w983981 V v, fun W w => i w⟩
theorem w323963 {S : (κ → ℂ) → Prop} (h : w671894 R S) (l : R ≤ R') : w671894 R' S := fun w x w' x' e => h w x w' x' fun P Q u v =>
  e P Q ⟨u.1.trans l, fun m => w802943 (u.2 m) l⟩ ⟨v.1.trans l, fun m => w802943 (v.2 m) l⟩
omit [Fintype κ] in
theorem w117227.up {f : MvPolynomial κ ℤ} (h : w117227 R f) (l : R ≤ R') : w117227 R' f := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem w851393.up {η : ℂ} (h : w851393 R η) (l : R ≤ R') : w851393 R' η := h.imp fun _ u => ⟨u.1, u.2.1.up l, u.2.2⟩
omit [Fintype κ] in
theorem v636921 {x y z : κ → ℂ} (h : w478944 x y) (h' : w478944 y z) : w478944 x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
omit [Fintype κ] in
theorem w543813 (z : w810138.F.v556251 X (w357546 Θ) Z) {p x} (m : p ∈ X) (e : w478944 (Θ p) x)
    (h : ∀ f : MvPolynomial κ ℂ, (∀ y, (∃ q ∈ Z, w478944 (Θ q) y) → eval y f = 0) → eval x f = 0) : p ∈ Z := by_contra fun u => by
  obtain ⟨_, ⟨k, f, hk, -, rfl⟩, f1, f2⟩ := w756166 z m u
  exact f2 ((w056784.P.w312548 hk e).1 (h f fun y ⟨q, v, w⟩ => (w056784.P.w312548 hk w).2 (f1 q v)))
theorem v651521 (w684624 : w327192) (b : w524132 R) (k : Fintype.card κ ≤ R) (m : MapsTo σ (w175273.v202846 D μ₀) X) (z : w810138.F.v556251 X (w357546 Θ) Z) (d : w688233 Θ R Z)
    (l : A 20 R ≤ R') : w838303 D μ₀ (fun μ => Θ (σ μ)) R' (v024928 (w175273.v202846 D μ₀) σ Z) := by
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (w684624 κ R b k).2 _ d
  refine ⟨η, a.up l, 𝓔, fun f u => (e1 f u).up l, Set.ext fun μ => and_congr_right fun u => ⟨?_, fun h => ?_⟩⟩
  · rintro h f v x ⟨_, rfl, w⟩
    exact (e2 x).2 (fun f t => t x ⟨_, h, w⟩) f v
  · exact w543813 z (m u) (w906773 _) ((e2 _).1 fun f v => h f v _ ⟨μ, rfl, w906773 _⟩)
theorem w857745 (w684624 : w327192) (b : w524132 R) (k : Fintype.card κ ≤ R) (d : w688233 Θ R (v609327 X Θ σ (w175273.v202846 D μ₀))) {V}
    (v : w838303 D μ₀ (fun μ => Θ (σ μ)) R' V) (l : R' ≤ R) : w688233 Θ (A 9 R) (v609327 X Θ σ V) := by
  obtain ⟨η, a, 𝓔, e1, rfl⟩ := v
  rintro w x w' x' e ⟨p, ⟨m, μ, u, q⟩, t⟩
  obtain ⟨p', ⟨m', ν, u', q'⟩, t'⟩ := w323963 d (w214441 9 R) w x w' x' e ⟨p, ⟨m, μ, u.1, q⟩, t⟩
  have := (w684624 κ R b k).1 η 𝓔 (a.up l) (fun f u => (e1 f u).up l) w x w' x' e fun f i s s0 =>
    u.2 f i _ ⟨μ, rfl, v636921 (v636921 q t) ⟨s, s0, rfl⟩⟩
  refine ⟨p', ⟨m', ν, ⟨u', ?_⟩, q'⟩, t'⟩
  rintro f i _ ⟨_, rfl, s, s0, rfl⟩
  obtain ⟨s', s1, rfl⟩ := v636921 q' t'
  have := this f i (s * s'⁻¹) (mul_ne_zero s0 (inv_ne_zero s1))
  rwa [mul_smul, inv_smul_smul₀ s1] at this
theorem v294300 (w684624 : w327192) (b : w524132 R) (k : Fintype.card κ + 1 ≤ R) (m : MapsTo σ (w175273.v202846 D μ₀) X) (w457948 : w810138.F.v827334 X Θ 𝒯)
    (z : w810138.F.v556251 X (w357546 Θ) (v609327 X Θ σ (w175273.v202846 D μ₀))) (d : w688233 Θ R (v609327 X Θ σ (w175273.v202846 D μ₀))) (l : A 20 R ≤ R') :
    ∃ ζ, w851393 R' ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, w117227 R' P) ∧ v439092 (fun μ => Θ (σ μ)) (w175273.v202846 D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0} := by
  classical
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (w684624 κ R b (by omega)).2 _ d
  have ev : ∀ (x : κ → ℂ) i (T : Finset κ), aeval (fun o : Option κ => o.elim η x)
      (MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j) : MvPolynomial (Option κ) ℤ) = x i * ∏ j ∈ T, x j := fun x i T => by simp
  refine ⟨η, a.up l, 𝓔, {f | ∃ i, ∃ T ∈ 𝒯, f = MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j)}, ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro f (u | ⟨i, T, -, rfl⟩)
    · exact (e1 f u).up l
    refine w117227.up (R := Fintype.card κ + 1) ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩ (k.trans ((w214441 20 R).trans l))
    · have := totalDegree_finset_prod (R := ℤ) T fun j => MvPolynomial.X (some j)
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      have := T.card_le_univ
      omega
    · simp only [MvPolynomial.X]
      rw [← monomial_sum_one, monomial_mul, coeff_monomial]
      split_ifs <;> simp <;> positivity
  · rintro ⟨μ, u, s, s0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (w457948.ne _ (m u))
    obtain ⟨T, t1, t2⟩ := w457948.w344779 _ (m u)
    refine ⟨(e2 _).2 fun f t => t _ ⟨_, ⟨m u, μ, u, w906773 _⟩, s, s0, rfl⟩, _, ⟨i, T, t1, rfl⟩, ?_⟩
    rw [ev]
    exact mul_ne_zero (mul_ne_zero s0 hi) (Finset.prod_ne_zero_iff.2 fun j v => mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 j v))
  · rintro ⟨h, _, ⟨i, T, t, rfl⟩, u⟩
    rw [ev, mul_ne_zero_iff] at u
    obtain ⟨p, v, w⟩ := w457948.image x (Function.ne_iff.2 ⟨i, u.1⟩) ⟨T, t, u.2⟩ fun k f hk o =>
      (e2 x).1 h f fun y ⟨q, v, w⟩ => (w056784.P.w312548 hk w).2 (o q v.1)
    obtain ⟨-, μ, m', q⟩ := w543813 z v w ((e2 x).1 h)
    exact ⟨μ, m', v636921 q w⟩
end
theorem w330328 {F : ℕ → ℕ} (g : w265480 F) (hF : ∀ R, w524132 R → F R ≤ ack 23 R) {s Q : ℕ} (h : Q ≤ F^[12] (s + 65536)) (δ : ℕ) :
    F^[9] (δ + Q) ≤ w927159 (δ + s) := by
  have t : δ + s + 65536 + (9 + 13) ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (w092640.w075445 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  refine le_trans ?_ (((w092640.fin g hF (Nat.le_add_left _ (δ + s)) (9 + 13)).trans (ack_le_ack (by norm_num) t)).trans (ack_succ_succ 25 _).ge)
  rw [Function.iterate_add_apply]
  exact g.mono.iterate 9 (w092640.L.ad g (x := δ + s + 65536) (i := 0) (j := 12) (show δ ≤ δ + s + 65536 by omega)
    (h.trans (g.mono.iterate 12 (by omega))))

def w861712 (F : ℕ → ℕ) : Prop := w139441 fun _ D μ₀ => ∀ R N, w524132 R → v721114 D R → 0 < N → N ≤ R → ∃ (g r : ℕ) (B : w892357 g) (𝔲 : w228282.Sub r)
  (e : v200799 D μ₀ r B 𝔲), w350125 e (F R) ∧ ∀ M Λ, w056784.v080436 9 g M → (F R).factorial ∣ M → e.v854328 M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
theorem w791585 (fx : w299695.w409063) (w603763 : w594480) (l1 : w436873) (w377185 : w390190) (w684624 : w327192) (opt : w797695) (lm : w860035) (w741975 : w232756) {F : ℕ → ℕ} {S : w911996} (w779923 : w265480 F)
    (hF : ∀ R, w524132 R → F R ≤ ack 23 R) (nm : w399838.w451509 F S) (emb : w861712 F) (grp : w975890 F) (w318025 : w724384 F S) (hx : w679305 F S) (rat : w275580 F S)
    (w645297 : w335099 F) : w075803 := fun n D μ₀ N s h₀ h₁ w314287 w788649 => by
  have lt := w576097 w779923
  obtain ⟨g, r, B, 𝔲, e, s1, w499190⟩ := emb n D μ₀ h₀ (s + 65536) N (Nat.le_add_left _ _) (w092640.w750059 h₁ (Nat.le_add_right _ _)) w314287 (by omega)
  have w575353 := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 w575353 w499190
  obtain ⟨M, hM⟩ : ∃ M, M = N * (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have m0 : 0 < M := (Nat.mul_pos w314287 (Nat.factorial_pos _)).trans_eq hM.symm
  have lv : ∀ k ≤ 9, w056784.v080436 k g M := fun k l => ⟨m0,
    ((Nat.factorial_dvd_factorial ((w299695.w848451 l _).trans (Nat.le_add_right _ _))).mul_left N).trans hM.symm.dvd⟩
  have w497427 := lv 9 le_rfl
  have w894543 : 3 ∣ M := w497427.v177035 (by norm_num) (w299695.w718892 9 (by omega))
  have w269440 : N * (F R).factorial ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hM.symm.dvd
  obtain ⟨Λ, gp, w674330⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0 ((dvd_mul_left _ N).trans w269440)
  have w717726 := w299695.w633640 95 M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.card (w228282.w247873 g r M × Fin ((S.C B.D).r M)) + 1 + (E 95 M + R) := ⟨_, rfl⟩
  have w378991 : Q ≤ F^[12] (s + 65536) := by
    have w797981 := s1.2.1
    have c0 : ∀ {y}, y ≤ s + 65536 → w092640.L F (s + 65536) 0 y := id
    have c1 : ∀ {y}, y ≤ R → w092640.L F (s + 65536) 1 y := fun h => h.trans hR.ge
    have w243174 : w092640.L F (s + 65536) 6 M := hM ▸ (c0 (by omega)).v665522 w779923 (w092640.L.v761038 w779923 (w092640.L.ad w779923 (i := 3)
      (w029068 w779923 (Nat.le_add_left _ g) ((c1 (show g ≤ R by omega)).ad w779923 (c0 (Nat.le_add_left _ _)))) ((c1 le_rfl).up w779923)))
    have a2 : w092640.L F (s + 65536) 8 (E 95 M + R) := w092640.L.ad w779923 (i := 7) (w029068 w779923 w497427.w744622 w243174) (c1 le_rfl)
    have ar := c1 (show r ≤ R by omega)
    have w412269 := c1 (show g ≤ R by omega)
    have o := c0 (show 1 ≤ s + 65536 by omega)
    refine le_trans ?_ ((((((ar.v665522 w779923 ar).ad w779923 o).v665522 w779923 (w243174.w613781 w779923 (w412269.ad w779923 w412269))).v665522 w779923 (a2.up w779923)).ad w779923 o).ad w779923 a2)
    rw [hQ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul (w092640.w873003 _ _ _)
      (nm.nm _ M _ (w899648 s1.2.2.1.1 (Nat.le_add_left _ _)) ⟨m0, w894543, by omega⟩).r)) _
  have w379032 := fun δ {i} (l : i ≤ 9) => (w805401 w779923 l (δ + Q)).trans (w330328 w779923 hF w378991 δ)
  have sq := fun y (l : Q ≤ y) => w092640.w302158 s1 (show R ≤ y by omega)
  replace hx := fun y (l : Q ≤ y) => hx g r M y B w497427 ⟨by omega, (sq y l).2.1⟩ (sq y l).2.2.1
  have w774495 := fun y (l : Q ≤ y) => show w524132 y from (sq y l).2.2.1.1.1
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 w894543).1
  obtain ⟨w415444, mp, du⟩ := w741975 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨w807418, up⟩ := du _ (w318025 n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) w497427 (by omega) gp)
  replace rat := rat n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) w497427 (by omega) gp
  obtain ⟨𝒯, w457948⟩ := L.mod
  have sep := L.sep
  have alg := L.alg
  dsimp only at hx
  generalize w228768 (w228282.co M) ((S.C B.D).θ M) = Θ at *
  have op := w465404 fx w603763 h₀ gp.1 w457948 w415444 mp w807418 up
  have no := (fx.w602140 _ _ _ _ _ w457948).1
  have le : ∀ y i, y ≤ F^[i] y := fun y i => w805401 (m := 0) (n := i) w779923 (Nat.zero_le _) y
  have a3 : ∀ y i, A 20 (F^[i] y) ≤ F^[3 + i] y := fun y i =>
    ((w599283 (by norm_num) _).trans (w283641 w779923 3 _)).trans (Function.iterate_add_apply F 3 i y).ge
  have hU : ∀ y ≥ Q, ∀ U : w508236 n, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U ≤ Submodule.span ℚ {x ∈ U | w384056 y x} →
      w810138.F.v556251 (B.X r) (w357546 Θ) (v609327 (B.X r) Θ e.σ (v232593 D μ₀ U)) ∧ w688233 Θ (F^[2] y) (v609327 (B.X r) Θ e.σ (v232593 D μ₀ U)) := fun y l U u v => by
    rcases (v232593 D μ₀ U).eq_empty_or_nonempty with z | ⟨μ, m⟩
    · rw [show v609327 (B.X r) Θ e.σ (v232593 D μ₀ U) = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, _, t, _⟩ => z.le t]
      exact ⟨no.empty, fun _ _ _ _ _ ⟨_, t, _⟩ => t.elim⟩
    obtain ⟨ad, -, w784294⟩ := (w377185 n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u μ m
    have c := (alg _ _ (((l1 g r B).2 _ _).1 ad).1).1.1
    rw [show v609327 (B.X r) Θ e.σ (v232593 D μ₀ U) = w059429 M (v460018 (e.w573261 U) (e.σ μ)) from Subset.antisymm
      (fun p ⟨a, ν, b, q⟩ => w253176 (singleton_subset_iff.2 (w784294.ge ⟨ν, b, rfl⟩)) ((sep _ (mp.mem b.1) _ a).1 q)) fun p a => by
        have w043532 := w042137 c a
        obtain ⟨γ, c1, δ, c2, p₀, w915672, w905775⟩ := a
        obtain ⟨ν, b, rfl⟩ := w784294.le w915672
        exact ⟨w043532, ν, b, (sep _ (mp.mem b.1) _ w043532).2 ⟨γ, c1, δ, c2, _, rfl, w905775⟩⟩]
    exact ⟨c, (hx (F y) (l.trans (lt y).le)).1 _ _ ad (w645297 n D μ₀ h₀ g r B 𝔲 e y U (sq y l) u v ⟨μ, m⟩)⟩
  have hT := fun y (l : Q ≤ y) => hU y l ⊤ (fun _ _ _ _ => trivial) fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, fun j => ?_⟩)
    rw [Pi.single_apply]
    split_ifs <;> simp <;> omega
  simp only [w504903] at hT
  have w085608 := fun {i} (l : i ≤ 9) => w379032 0 l
  simp only [zero_add] at w085608
  have f1 : F Q ≤ w927159 s := w085608 (i := 1) (by norm_num)
  refine ⟨Λ, _, inferInstance, fun μ => Θ (e.σ μ), w092640.v498322 w674330 ((w779923.mono (by omega)).trans f1), 
    w499190 M Λ w497427 ((Nat.factorial_dvd_factorial (lt R).le).trans ((dvd_mul_left _ N).trans w269440)) gp,
    ⟨le_trans (by omega) ((lt Q).le.trans f1), fun μ₁ m => ?_, ?_, fun μ m μ' m' h => ?_, fun V v => ?_,
      v294300 w684624 (w774495 _ (le Q 2)) (le_trans (by omega) (le Q 2)) mp.mem w457948 (hT Q le_rfl).1 (hT Q le_rfl).2 ((a3 Q 2).trans (w085608 (by norm_num)))⟩,
    fun ω U u v => ?_, fun Γ l a V b v c => ?_⟩
  · obtain ⟨k, w456038, χ, f, w475049, w303567⟩ := rat μ₁ m
    exact ⟨k, w456038.trans f1, χ, f, fun i => ⟨w092640.ht (w475049 i).1 f1, (w475049 i).2⟩, w303567⟩
  · rintro ⟨μ, m, t, t0, z⟩
    exact w457948.ne _ (mp.mem m) ((smul_eq_zero_iff_right t0).1 z.symm)
  · obtain ⟨_, rfl, q⟩ := h.ge ⟨μ', rfl, w906773 _⟩
    exact (mp.sep _ m _ m').1 q
  · obtain ⟨c1, c2, -⟩ := op V (opt n D μ₀ h₀ Λ Λ V le_rfl gp.1 gp.1 v).1
    refine ⟨{f | ∀ y, (∃ q ∈ v609327 (B.X r) Θ e.σ V, w478944 (Θ q) y) → eval y f = 0}, c2.symm.trans (Set.ext fun μ => and_congr_right fun u =>
      ⟨?_, fun h => w543813 c1 (mp.mem u) (w906773 _) fun f t => h f t _ ⟨μ, rfl, w906773 _⟩⟩)⟩
    rintro h f t x ⟨_, rfl, w⟩
    exact t x ⟨_, h, w⟩
  · have q := (Nat.le_add_left Q ω).trans (le _ 2)
    obtain ⟨c1, c2⟩ := hU (ω + Q) (Nat.le_add_left _ _) U u (v.trans (Submodule.span_mono fun _ t => ⟨t.1, w092640.ht t.2 (Nat.le_add_right _ _)⟩))
    convert v651521 w684624 (w774495 _ q) (by omega) mp.mem c1 c2 ((a3 _ 2).trans (w379032 ω (by norm_num))) using 1
    refine Set.ext fun μ => ⟨?_, fun ⟨m, _, ν, t, w⟩ => let ⟨γ, i, z⟩ := (mp.sep _ t.1 _ m).1 w; ⟨γ, i, ν, t, z⟩⟩
    rintro ⟨γ, i, ν, t, rfl⟩
    have m := w175273.v568754.w509195.v509008 (γ := γ) (gp.1.1 γ i) t.1
    exact ⟨m, mp.mem m, ν, t, (mp.sep _ t.1 _ m).2 ⟨γ, i, rfl⟩⟩
  · obtain ⟨v', o⟩ := opt n D μ₀ h₀ Λ Γ V l gp.1 a v
    obtain ⟨c1, -, w915672⟩ := op V v'
    have q := fun i => (Nat.le_add_left Q b).trans (le _ i)
    have w105579 := q 2
    have w862949 := q 4
    obtain ⟨d1, d2, d3⟩ := (hx _ (q 3)).2 _ c1 (w323963 (w857745 w684624 (w774495 _ w105579) (by omega) (hT _ (Nat.le_add_left Q b)).2 c
      ((Nat.le_add_right b Q).trans (le _ 2))) ((w779923.le _).trans (w922984 w779923 le_rfl)))
    have u4 : F (F^[3] (b + Q)) ≤ F^[4] (b + Q) := w922984 w779923 le_rfl
    have i : {W | w348806 D μ₀ Γ V W} ⊆ (fun 𝒮 => v024928 (w175273.v202846 D μ₀) e.σ (Set.sUnion 𝒮)) ''
        𝒫 {W | w810138.F.w061664 (B.X r) (w357546 Θ) (w060384 M ⊥) (v609327 (B.X r) Θ e.σ V) W} := fun W w => by
      obtain ⟨𝒲, w247127, rfl⟩ := o W w
      refine ⟨{W' | w810138.F.w061664 (B.X r) (w357546 Θ) (w060384 M ⊥) (v609327 (B.X r) Θ e.σ V) W' ∧ v024928 (w175273.v202846 D μ₀) e.σ W' ∈ 𝒲}, fun _ t => t.1,
        Subset.antisymm (fun μ ⟨m, W', t, z⟩ => ⟨_, t.2, m, z⟩) fun μ ⟨W₀, t, z⟩ => ?_⟩
      obtain ⟨W', t1, rfl⟩ := w915672 W₀ (w247127 W₀ t)
      exact ⟨z.1, W', ⟨t1, t⟩, z.2⟩
    refine ⟨(d1.powerset.image _).subset i, (ncard_le_ncard i (d1.powerset.image _)).trans ((ncard_image_le d1.powerset).trans ?_), fun W w => ?_⟩
    · rw [ncard_powerset _ d1]
      exact le_trans (w092640.L.w613781 w779923 (x := b + Q) (i := 0) (j := 4) (show 2 ≤ b + Q by omega) (d2.trans u4)) (w379032 b (by norm_num))
    obtain ⟨𝒮, t, rfl⟩ := i w
    refine v651521 w684624 (w774495 _ w862949) (by omega) mp.mem ?_ (fun w x w' x' z ⟨p, ⟨W', t1, t2⟩, w823203⟩ =>
      let ⟨p', w748634, w874698⟩ := w323963 (d3 W' (t t1)) u4 w x w' x' z ⟨p, t2, w823203⟩; ⟨p', ⟨W', t1, w748634⟩, w874698⟩) ((a3 _ 4).trans (w379032 b (by norm_num)))
    have f := d1.subset t
    clear w
    induction 𝒮, f using Set.Finite.induction_on with
    | empty => rw [sUnion_empty]; exact no.empty
    | insert _ _ ih => rw [sUnion_insert]; exact no.union _ _ (t (mem_insert _ _)).1.1 (ih fun _ u => t (mem_insert_of_mem _ u))
end w837530.Q
