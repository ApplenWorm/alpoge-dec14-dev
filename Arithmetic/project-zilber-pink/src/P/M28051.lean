import P.M88438
import P.M94746
import P.M09161
import P.M60658

set_option autoImplicit false
noncomputable section
namespace w399838.w922160.w345090
open w581521 MvPolynomial w909238 w399838.w558391 w399838.K w693945 Q.H
open w891328.w374256 (w266092 v751435)

theorem w741324 {σ τ : Type} {R : ℕ} {P : σ → MvPolynomial τ ℂ} (h : ∀ i, (P i).totalDegree ≤ R) (H : MvPolynomial σ ℂ) :
    (bind₁ P H).totalDegree ≤ R * H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d m => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))) ?_)
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree m)
theorem w374330 (x : ℕ) : A 9 (w927159 x) ≤ w927159 (x + 1) := by
  have : ∀ j m y, ack m (y + j) ≤ ack (m + j) y := fun j => j.rec (fun _ _ => le_rfl) fun j i m y =>
    (ack_succ_right_le_ack_succ_left m (y + j)).trans ((i _ y).trans_eq (by rw [Nat.add_right_comm, Nat.add_assoc m j]))
  exact (J.w424496 6 9 _).trans ((this 9 7 _).trans ((ack_mono_left _ (by decide)).trans_eq (ack_succ_succ 19 (x + 9)).symm))
theorem v324100 {x y : ℕ} (h : x < y) : w927159 x + 1 ≤ w927159 y := ack_strictMono_right 20 (Nat.add_lt_add_right h 9)
attribute [local irreducible] A w927159
variable (lv : w581521.F.w249175) (fr : v568754.w640954) (ho : v568754.w444342) (w357546 : v568754.w846000) (w131407 : B.w645653) (n1 : w810138.F.w966260)
include lv fr ho
theorem v642264 {D : w063846} {r k : ℕ} {θ : Fin r → w196953 D.L D.y₀ → ℂ} {Γ} (le : Γ ≤ D.w499190 1) (h : ∀ i, w232148 D.L D.y₀ Γ k (θ i)) :
    ∃ φ, ∀ y ∈ D.X, v439092 D.L D.y₀ θ {y} = w909238.w915899 {y} φ := by
  obtain ⟨d, d0, w287158, up', -⟩ := v568754.w558391.w622782 lv fr ho le
  choose φ _ p2 using fun i => up' _ _ (h i)
  have w579066 := fun y F h => pow_ne_zero k (d0 y F h)
  have w207706 : ∀ y F, w012146 D.L D.y₀ y F → (φ · y) = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  refine ⟨fun y i => φ i y, fun y u => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, rfl, F, h, s, s0, e⟩
    exact ⟨_, rfl, _, div_ne_zero s0 (w579066 _ F h), by beta_reduce; rw [w207706 _ F h, smul_smul, div_mul_cancel₀ _ (w579066 _ F h)]; exact e⟩
  · rintro ⟨_, rfl, s, s0, e⟩
    exact (w287158 _ u).elim fun F h => ⟨_, rfl, F, h, _, mul_ne_zero s0 (w579066 _ F h), by beta_reduce at e; rw [e, w207706 _ F h, smul_smul]; rfl⟩
include w357546 w131407 n1
theorem fin : w383877 := fun w144888 w731930 w222901 n L J M s m sl M0 w654583 l Γ w899098 r' Θ w183258 m₀ => by
  obtain ⟨R, w588463, k, B, r, θ, ζ, 𝒬, w894435, w097175, w087246, w105579⟩ := w731930 n L J M s m sl M0 w654583 l Γ w899098 r' Θ w183258 m₀
  obtain ⟨w283160, el⟩ := w222901 n L J M R m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 w654583 (l.trans k) r θ ζ w097175
  have m1 : w499190 L J M ≤ w499190 L J 1 := fun _ u => v568754.w648609 (D := ⟨n, L, J, m⟩) lv (v568754.v905798 (M := M) lv u)
  obtain ⟨φ, c1⟩ := w097175.form.elim fun _ u => v642264 (D := ⟨n, L, J, m⟩) lv fr ho m1 u.2.2.1
  obtain ⟨Z, c2⟩ := w894435.form.elim fun _ u => v642264 (D := ⟨n, L, J, m⟩) lv fr ho (inf_le_right.trans m1) u.2.2.1
  have w617143 : ∀ y ∈ v202846 L J, Z y ∈ v439092 L J Θ {y} := fun y u => (c2 y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
  have w358612 : ∀ y ∈ v202846 L J, ∀ x ∈ v439092 L J Θ {y}, ∀ P ∈ 𝒬, ∃ t : ℂ, v644959 P x = t • φ y := fun y u x w P p =>
    ((w105579 y u x w).1 P p).elim (fun e => ⟨0, e.trans (zero_smul _ _).symm⟩) fun e => by
      obtain ⟨_, rfl, t, -, e⟩ := (c1 y u).le e
      exact ⟨t, e⟩
  have hc : ∀ j (G : MvPolynomial (Fin r) ℂ), (homogeneousComponent j G).IsHomogeneous j := homogeneousComponent_isHomogeneous
  have im : ∀ y ∈ v202846 L J, ∀ G, (∀ x ∈ v439092 L J θ {y}, eval x G = 0) ↔
      ∀ P ∈ 𝒬, ∀ j ≤ G.totalDegree, ∀ x ∈ v439092 L J Θ {y}, eval (v644959 P x) (homogeneousComponent j G) = 0 := fun y u G => by
    refine ⟨fun h P p j o x w => (w358612 y u x w P p).elim fun t e => ?_, fun h x w => ?_⟩
    · rw [e, w228282.w145791 (hc j G), (v532100 G _).1 (fun s z => h _ ((c1 y u).ge ⟨y, rfl, s, z, rfl⟩)) j o, mul_zero]
    obtain ⟨P, p, a⟩ := (w105579 y u _ (w617143 y u)).2
    obtain ⟨t, e⟩ := w358612 y u _ (w617143 y u) P p
    obtain ⟨_, rfl, s, z, rfl⟩ := (c1 y u).le w
    refine (v532100 G _).2 (fun j o => ?_) s z
    have := h P p j o _ (w617143 _ u)
    rw [e, w228282.w145791 (hc j G)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (e ▸ a)))
  have w245592 : w620157 L J Θ (Γ ⊓ w499190 L J M) (w927159 s) ζ := ⟨w894435.card.trans w588463.le, w894435.form.imp fun _ u => ⟨u.1, u.2.1.trans w588463.le, u.2.2⟩, w894435.ne,
    w894435.sep, w894435.alg.imp fun _ u => ⟨u.1, w084999 u.2.1 w588463.le, u.2.2⟩, w894435.eqn.imp fun _ => Exists.imp fun _ u => ⟨fun P p => w084999 (u.1 P p) w588463.le, u.2⟩⟩
  suffices h : _ ∧ _ from ⟨ζ, w245592, h.1, h.2, w461931 (D := ⟨n, L, J, m⟩) lv fr ho w357546 w131407 n1 w144888 sl.1 M0 w899098 w245592 h.1 h.2⟩
  have w277002 : 65536 ≤ R := B
  refine ⟨fun V c => ⟨w144888 n L J r' Θ _ _ ζ Γ V w894435 inf_le_left c, fun δ d e K e0 f z w292559 => ?_⟩, fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have w219224 := fun P p i d => IntermediateField.adjoin_simple_le_iff.2 z ((w087246 P p i).2 d)
    have w321856 : v748001 L J θ (Γ ⊓ w499190 L J M) Θ K R := ⟨w894435.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, w894435.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := w894435.eqn
      have w := fun P x => v751435 (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := w617143 y u
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ v439092 L J Θ (v202846 L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ w909238.w915899 {y'} Z := (c2 y' u').le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      obtain ⟨P, p, o⟩ := (w105579 y u _ (w617143 y u)).2
      obtain ⟨a, e1⟩ := w358612 y u _ (w617143 y u) P p
      obtain ⟨b, e2⟩ := w358612 y' u' _ ⟨y', rfl, b'⟩ P p
      have w694113 : v644959 P (σ ∘ Z y) = σ ∘ v644959 P (Z y) := funext fun i => by
        have : MvPolynomial.map σ.toRingHom (P i) = P i := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (fx _ (w219224 P p i d))
        exact (congrArg (eval (σ ∘ Z y)) this.symm).trans ((eval_map _ _ _).trans (eval₂_comp σ.toRingHom (Z y) (P i)).symm)
      have a0 := (map_ne_zero σ).2 (left_ne_zero_of_smul (e1 ▸ o))
      have w277002 : b ≠ 0 := fun v => o (_root_.funext fun i => σ.injective ((congrFun (w694113.symm.trans e2) i).trans (by simp [v])))
      refine ⟨_, u', (congrArg _ (c1 _ u)).trans ((w266092 σ (div_ne_zero w277002 a0) (_root_.funext fun i => ?_)).trans (c1 _ u').symm),
        (congrArg _ (c2 _ u)).trans ((w266092 σ t0 e).trans (c2 _ u').symm)⟩
      have := congrFun (w694113.symm.trans e2) i
      rw [e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]
      exact (map_mul σ _ _).symm.trans this⟩
    obtain ⟨a1, a2, a3⟩ := w881619.w374256.w580305 w283160 (lt_of_lt_of_le (by omega) (w001584 R)) (w320304.mono w588463.le) Γ
      ⟨w899098.1, w899098.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z w321856 w292559
    have w802905 : ∀ e, (R : ℝ) * w131897 n (w927159 R) δ e ≤ w131897 n (w927159 (w927159 s)) δ e := fun e => by
      exact_mod_cast w881619.w374256.w910803 n δ e (w001584 R) le_rfl (v324100 w588463)
    have w538570 : ∀ e, (w131897 n (w927159 R) δ e : ℝ) ≤ w131897 n (w927159 (w927159 s)) δ e := fun e =>
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))).trans (w802905 e)
    have d0 := Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right (w538570 e) d0), fun W o => ⟨?_, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q =>
      ⟨fun x m i => (q.1 x m i).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d.cast_nonneg) (mul_le_mul_of_nonneg_right (w538570 1) d.cast_nonneg) _), q.2⟩⟩⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨{H | ∃ G ∈ 𝒢, ∃ P ∈ 𝒬, ∃ j ≤ G.totalDegree, H = bind₁ P (homogeneousComponent j G)}, ?_, g2.trans (Set.ext fun y =>
      and_congr_right fun u => ⟨fun h => ?_, fun h G g => (im y u G).2 fun P p j o x w =>
        (w228282.w979088 _ _ _).symm.trans (h _ ⟨G, g, P, p, j, o, rfl⟩ x w)⟩)⟩, c⟩ <;> rintro _ ⟨G, g, P, p, j, o, rfl⟩
    · refine ⟨(Nat.cast_le.2 ((w741324 (fun i => (w087246 P p i).1.1) _).trans (Nat.mul_le_mul_left _ ((hc j G).totalDegree_le.trans o)))).trans ?_,
        w310772.1 (w077279 (w564706 j (w310772.2 (g1 G g).2)) fun i => w310772.2 (w219224 P p i))⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (g1 G g).1 R.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (w802905 e) d0))
    · exact fun x w => (w228282.w979088 _ _ _).trans ((im y u G).1 (h G g) P p j o x w)
  obtain ⟨η, ⟨P₀, p⟩, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  have E : A 9 (w927159 (ω + R)) ≤ w927159 (ω + w927159 s) := (w374330 _).trans (w320304.mono (by omega))
  have w491011 : R ≤ w927159 (ω + R) := le_add_self.trans (w001584 _)
  beta_reduce at p x ⊢
  generalize w927159 (ω + R) = N, w927159 (ω + w927159 s) = E' at E w491011 p x ⊢
  have BN : w524132 N := B.trans w491011
  have B' := w641148 (j := 4) BN
  obtain ⟨-, -, ξ, a1, -, -, a3, -⟩ := v783589.w397363 _ {z | w123946 (A 4 N) z} B' fun _ h => h
  have e : A 1 (A 4 N) ≤ A 1 (A 4 N) := le_rfl
  have e' : A 5 (A 4 N) ≤ E' := w400815.le.trans E
  refine ⟨ξ, w728843 (w060607.w758391 a1 ((w693945.up e).trans e')), {H | w117227 E' H ∧ ∀ v ∈ w059429 (w499190 L J M) S, ∀ x ∈ v439092 L J Θ {v},
    aeval (fun o => o.elim ξ x) H = 0}, fun _ => And.left, Set.ext fun v => ⟨fun h => ⟨(y.le h).1, fun H g => g.2 v h⟩, fun h =>
      y.ge ⟨h.1, fun G g => ?_⟩⟩⟩
  obtain ⟨G', g1, g2⟩ := v600458 BN (w097175.card.trans w491011) (w909238.w813371.w313822 BN p.1 p.2.1 p.2.2) (x G g)
  refine fun x₁ o₁ => (g2 x₁).symm.trans ((im v h.1 G').2 (fun P p' j o w w' => ?_) x₁ o₁)
  obtain ⟨Q, s1, s2⟩ := w534536 (w641148 (j := 3) BN) ((Fintype.card_fin r').trans_le (v381367 (w894435.card.trans w491011)))
    ((Fintype.card_fin r).trans_le (v381367 (w097175.card.trans w491011))) (fun i => w456392 (w087246 P p' i).1 (v381367 w491011)) (H := homogeneousComponent j G')
    ⟨(hc j G').totalDegree_le.trans (o.trans g1.1), fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [g1.2 d, w060607.w031921 (w220534 BN (by decide))]⟩
  obtain ⟨H, h1, h2⟩ := w057762 v783589.w085240 a3 (R := E') ((w693945.up (w693945.ad B' e (v381367 le_rfl))).trans e') ((w693945.up (v665522 B' (w249014 B' e) (w693945.up e))).trans e')
    (w456392 s1 w400815.le)
  exact (s2 w).symm.trans ((h2 w).1 (h.2 H ⟨h1, fun t u z z' => (h2 z).2 ((s2 z).trans ((im t (y.le u).1 G').1
    (fun x o => (g2 x).trans ((y.le u).2 G g x o)) P p' j o z z'))⟩ w w'))
end w399838.w922160.w345090
