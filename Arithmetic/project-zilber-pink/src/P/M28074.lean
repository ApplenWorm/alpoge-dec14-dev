import P.M22063

set_option autoImplicit false
noncomputable section
namespace w581521.w248003.B
open Matrix NumberField Module L w608183.w123324
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 w767836 v734540 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (Val w779333 v921748 w972854)
open w926680 (w871141)
variable {S : w911996}
theorem w909258 {D : w063846} {U₀} (h : Top.w488272 D U₀) : Top.w976102 D := let ⟨E, p, a, _⟩ := h.2; ⟨E, p, a⟩
theorem w090264 {p c r : ℕ} (v : w793557 p) (h : ¬ p ∣ r) (d : c.factorial ∣ r) : c < p :=
  not_le.1 fun a => h ((v.hp.1.dvd_factorial.2 a).trans d)
theorem w623892 (w102136 : w722121 → w108477) (w378702 : w621504) (w269440 : w090718) (ne : w289900) (w408590 : v512523) (log : w938007) (w929797 : w813492) (w665164 : w413910) (x : Ext S) : w784099 S := by
  intro D U₀ s y hy k η R i σ hi hh top l _ v ε τ e hτ
  obtain ⟨r₀, _, r2, w641148⟩ := x.w265582.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, w265582⟩ := x.w265582.2.1 D (w909258 s) r₀ r2
  obtain ⟨_, w113447⟩ := x.ar.2.2.2.1 D
  obtain ⟨r, w575353, -, w113447⟩ := w113447 y k η hi hh
  obtain ⟨_, st⟩ := v791119 w269440 ne w408590 log w929797 D l
  obtain ⟨_, pl⟩ := v485645 (w102136 x.ar.2.1) w378702
  have := hi.2.1
  have w702372 := (Fact.out : l.Prime).pos
  have o : v522024 (K R (l ^ 2 * (9 * r₀)) ⊓ (w239167 (IntermediateField.adjoin ℚ {ζ})).subgroupOf (w239167 k)) := (w642305 R (by positivity)).v467638
    ⟨_, IntermediateField.adjoin.finiteDimensional az.isIntegral, fun _ a => a⟩
  obtain ⟨g₁, a1, N, a2, j, a3, -, w560602, w531508⟩ := st R v.κ _ _ 1 (one_mem _) (inf_le_left.trans (w755441 (dvd_mul_right _ _))) le_rfl
    (fun g a b c => mul_mem (mul_mem a c) (inv_mem a)) (o.v498322 w378702)
  obtain ⟨k', _, o'⟩ := (o.v467638 (w642305 R (pow_pos w702372 j))).mono w560602
  obtain ⟨r', r1, u⟩ := w088592 w378702 (k ⊔ k')
  replace u := w435785 u (dvd_mul_right r' (r * (c' + l + 3).factorial))
  obtain ⟨p, w, g, w747348, w583709, w462446, w810668, -⟩ := pl k N g₁ _ (a3 g₁ a1) (by positivity) ⟨k', inferInstance, o'⟩
    (fun q O σ a b c d => w455086 le_sup_left (u q O σ a b c d)) fun q O σ a b c d => o' σ (w455086 le_sup_right (u q O σ a b c d))
  have w042049 := w090264 w w462446 ((dvd_mul_left _ _).mul_left _)
  obtain ⟨m1, w066881⟩ := mul_mem a1 (a2 w747348)
  obtain ⟨γ, mk⟩ := R.ex (g₁ * g)
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, w265582, -⟩ := w265582 p w y γ w583709 (w641148 y hi.1 hy) ((w494461 (by omega) mk).1 (w755441 ((dvd_mul_left _ _).mul_left _) m1))
    (by omega) (w810668 ▸ w183225.1 w066881 _ (IntermediateField.mem_adjoin_simple_self ℚ ζ))
    (w113447 p w (mt (fun d => (d.mul_right _).mul_left _) w462446) (w810668 ▸ w183225.1 (g₁ * g).2)) (w810668 ▸ mk)
  have t := w665164 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk w265582
  obtain ⟨W, -, w247127, w187560, w850106, -⟩ := t l (by omega)
  obtain ⟨W', -, w392929, w705478, w231367, -⟩ := t 3 (by omega)
  refine (w531508 g w747348 ε e τ hτ).trans ?_
  rw [one_mul, ← w227850 v.κ w408590 log (w755441 (dvd_mul_right _ _) m1) e (mul_pos (mul_pos c0 w265582.frob.1) one_pos), w851904 _ w929797 w247127 w187560 w850106 e,
    ← w851904 i w929797 w392929 w705478 w231367 e]
  exact top.2 ε e _ (pow_mem (w755441 (R := R) ((dvd_mul_right _ _).mul_left _) m1) _)
theorem w444202 (x : w248785 S) {D : w063846} (s : Top.w976102 D) : ∃ c : ℕ, ∀ {y k η} (R : w878481 (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).w231743 k y →
    (S.C D).v489348 k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, w733712 r (K R (N ^ j)) := by
  obtain ⟨c, n, h⟩ := x D s
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, fun {y k η} R N X a b w314287 p q => ?_⟩
  obtain ⟨r, w575353, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (w606698 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos w575353 o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (w494461 (pow_pos w314287 j) m).2 (h _ q O σ γ (pow_pos w314287 j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, w314287.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (w183225.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine w407332 (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (w541109 q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd w314287 N.prod_primeFactors_dvd) _)
theorem v952775 (a a' n n' b b' c : ℕ) : ∃ e : ℕ, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => w541109 (w407332 x (w407332 x (w380233 x (I.trans (w380233 x (w693794 x a') (w380233 x (w693794 x a)
    (w380233 x (w541109 N n) (w541109 N n'))))) d) (w407332 x s (w407332 x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem w075365 (w102136 : w722121 → w108477) (w378702 : w621504) (w269440 : w090718) (ne : w289900) (w408590 : v512523) (log : w938007) (w929797 : w813492) : w049696 S := fun x D D' s s' => by
  obtain ⟨a, st⟩ := v791119 w269440 ne w408590 log w929797 D 3
  obtain ⟨a', st'⟩ := v791119 w269440 ne w408590 log w929797 D' 3
  obtain ⟨b, w517237⟩ := w444202 x.w265582.2.2.2.2.2 s
  obtain ⟨b', w277163⟩ := w444202 x.w265582.2.2.2.2.2 s'
  obtain ⟨c, pl⟩ := v485645 (w102136 x.ar.2.1) w378702
  refine (v952775 a a' (D.n ^ 2) (D'.n ^ 2) b b' c).imp fun e h y y' k η R R' i N r g₀ h1 h2 h3 h4 w314287 w575353 u m m' => ?_
  have := h1.2.1
  have w512593 := h2.1
  have w702372 := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast w314287
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have w862646 : 3 ≤ X := by linarith
  have w809400 : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact w380233 (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := w517237 R _ X h1 h2 M0 (by linarith) w809400
  obtain ⟨t', w823203, w748634, w874698⟩ := w277163 R' _ X h3 h4 M0 (by linarith) w809400
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (w755441 (dvd_mul_right _ _)) (w755441 (dvd_mul_right _ _))
  have op := fun j => (w642305 R (pow_pos M0 j)).v467638 (w642305 R' (pow_pos M0 j))
  have w396367 : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, w560602, w531508, w142267⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (w957964 R M0).1 (w957964 R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (w755441 (dvd_pow_self _ (by omega))) (w755441 (dvd_pow_self _ (by omega)))) (inf_le_left.trans (w755441 (w396367 _ _ (by omega))))) w531508
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, w747348, B, w583709, j', w462446, w810668, w623347, w355749⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).v498322 w378702)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (w755441 (w396367 j' _ (by omega))))).trans w623347
  obtain ⟨p, v, g, c1, c2, w915672, w905775, w383179⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (w462446 _ (mul_mem m1 (le (a2 w747348)))) (by positivity)
    ((op _).mono s2) (w435785 u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      w874698 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have w066881 := mul_mem w747348 (w583709 c1)
  have w894543 := mul_mem m1 (le (a2 w066881))
  have w258653 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 w066881)
  rw [← mul_assoc] at w894543
  refine ⟨p, v, _, c2, w905775, mt (·.mul_right _) w915672, ⟨w894543.1, mul_assoc _ g₂ g ▸ w142267 _ w066881⟩, ⟨w894543.2, w355749 g c1⟩,
    w873735.2 (w755441 (dvd_mul_left _ _) w258653.1), w873735.2 (w755441 (dvd_mul_left _ _) w258653.2), w383179.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) w809400 (by linarith) t1 w748634 ?_
  exact_mod_cast w810668.trans (Nat.mul_le_mul_left _ (w560602.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (w957964 R M0).2 (w957964 R' M0).2)))))
end w581521.w248003.B
