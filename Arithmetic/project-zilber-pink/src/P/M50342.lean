import P.M64651
import P.M25161

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w529457
open Matrix NumberField Module L w608183.w123324 B Filter Topology
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w415104 w370804)
open w209888 hiding v921748 v893965 w565168
open w209888.R (w445133 w671160 w405602 w121806 w210872 w190160 w451526 w342161 w768982 w420481)
open w608183 (Val w779333 v921748 w972854)
open w581521.LT (w512442 w953561 w894268)
open w926680 (w871141)
open scoped IntermediateField
variable {S : w911996}
theorem w995336 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w174216 : w387882) (w510753 : w761101) (log : w938007) (w378702 : w621504) (w481204 : w775030) (w322294 : w608183.w210422) (ty : w101737) {D U₀}
    (gen : ∃ c ≤ w608293, w399838.w693945.w886181 D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ w608293) (r2 : 2 < r₀) (w641148 : ∀ y ∈ D.X, y ∈ w398963 U₀ → w306800.w943200 D r₀ y)
    (w265582 : ∃ c, ∃ c' ≤ w608293, w399838.w693945.w185776 S D r₀ c c') : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w138110 S D U₀ c r₀ := by
  obtain ⟨c, c', _, -, w265582⟩ := w265582
  obtain ⟨b, _, w902116⟩ := gen
  obtain ⟨w⟩ := (w322294 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.w336717.1).1
  obtain ⟨g1, ⟨N, n1, w570428⟩, -⟩ := w902116 y U t B g m
  have n0 := w570428.1
  obtain ⟨r, k₁, _, w575353, w797567, w331580, w614456, h⟩ := w265582 y k η _ t ((B + 1) * N) (w641148 y i.1 hy) i o g1 (w694301 (by positivity) (B + 1) (by simp) fun a =>
    (w570428.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [w684624], h⟩) fun j => (g.w524655.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have w512593 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have w838305 : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    w541109 (le_of_eq_of_le (by push_cast; ring) (w407332 (w838305 p q) (v527400 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (w380233 (w838305 p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (w541109 (v527400 (a := B + 2) (by simp only [X]; linarith)) b))
        (v527400 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := w838305 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, w070838 x0 w575353 (by omega) (w797567.trans h0) (w093156 x0 _), inferInstance,
    w331580.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (w378702 k₁).2 q O σ p fun e => n ((w614456 q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn w706241 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (w488808 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ w183225.1 σ.2 a (l j)) (e ▸ hγ)
    ((w494461 (by omega) hγ).1 cn) (w510753 D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (w942966 w.κ).1 (v675756 w174216 w481204 g m ((w706241.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.w336717.1)
        ((w942966 _).2 (w616516 hA p)) ((w942966 _).2 (w616516 hA q)) (w672745 w.κ (w684624 t) ▸ (w942966 _).2 p') (w672745 w.κ (w684624 t) ▸ (w942966 _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨w090264 v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (w838305 p p.cast_nonneg)) (by omega))⟩
end w581521.w248003.w529457
namespace w581521.w248003.w529457
open Matrix NumberField Module L w608183.w123324 B Filter Topology
open w692049 (w793557 w277309 w962158 v080436 v155653)
open E (w870640 w767836 v734540 w202300 w415104 w370804)
open w209888 hiding v921748 v893965 w565168
open w209888.R (w445133 w671160 w405602 w121806 w210872 w190160 w451526 w342161 w768982 w420481)
open w608183 (Val w779333 v921748 w972854)
open w581521.LT (w512442 w953561 w894268)
open w926680 (w871141)
open scoped IntermediateField
theorem w234655 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (w378702 : w621504) {D : w063846} (w187845 : ∃ c ≤ w608293, w399838.w693945.w300103 S D c) {ζ : ℂ} (az : w399838.w123946 w608293 ζ) : ∃ c ≤ w399838.A 9 w608293, ∀ {y k η}, (S.C D).w231743 k y → (S.C D).v489348 k y η →
    ∃ (k₀ : w870640) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).w231743 k₀ y ∧ (S.C D).v489348 k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ w581013 r (w239167 k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, _, h⟩ := w187845
  obtain ⟨a, -, r, w575353, u, w797567⟩ := w399838.w693945.w216759 az w378702
  have : w608293 ≤ w608293 := le_rfl
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  refine ⟨c + 2 * (w608293 * (w608293 * (w608293 * (w608293 + 1)) + w608293)) + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    w445133 i' le_sup_left inferInstance, w671160 o' le_sup_left le_rfl, mul_pos d0 w575353, w766572 (w378702 k₀).2 u,
    w070838 (w838305 k o.1) d0 w575353 (by rwa [Nat.cast_natAbs, Int.cast_abs]) (w797567.trans (w693794 (w838305 k o.1) _))⟩
theorem w002553 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (w378702 : w621504) (mk : w109693) (w322294 : w608183.w210422) {D U₀ D' w804857} (w187845 : ∃ c ≤ w608293, w399838.w693945.w300103 S D c)
    (mf' : ∃ c ≤ w608293, w399838.w693945.w300103 S D' c) (w075365 : ∃ c ≤ w608293, w399838.w693945.w394579 S D D' c) (w728621 : ∃ N ≤ w608293, ∃ ζ, w399838.w123946 w608293 ζ ∧ ∃ c ≤ w608293, w399838.w693945.w288116 S D U₀ c N ζ)
    (w320075 : ∃ N ≤ w608293, ∃ ζ, w399838.w123946 w608293 ζ ∧ ∃ c ≤ w608293, w399838.w693945.w288116 S D' w804857 c N ζ) {a : ℕ} (_ : a ≤ w399838.A 3 w608293) {n₀ : ℕ} (_ : n₀ ≤ w608293) (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c ≤ w399838.A 40 w608293, ∀ y ∈ w398963 U₀, ∀ y' ∈ w398963 w804857, ∀ k η (k₁ : w870640) (r₁ : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η →
    (S.C D').w231743 k y' → (S.C D').v489348 k y' η → FiniteDimensional ℚ k₁ → w581013 r₁ (w239167 k₁) →
    ∃ (k' : w870640) (R : w878481 (S.C D) k' y) (R' : w878481 (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).w231743 k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : w793557 p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, w293723.w686899 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.w915899 N σ τ ∧
        R.w759782 σ p d ∧ R'.w759782 σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨N₁, _, ζ, z₁, c₁, _, n1, az, h₁⟩ := w728621
  obtain ⟨N₂, _, ζ', z₂, c₂, _, w570428, w078050, h₂⟩ := w320075
  obtain ⟨b₁, _, g₁⟩ := w234655 w774495 w378702 w187845 z₁
  obtain ⟨b₂, _, g₂⟩ := w234655 w774495 w378702 mf' z₂
  obtain ⟨c, _, h⟩ := w075365
  obtain ⟨w⟩ := (w322294 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional w078050.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  have := (IntermediateField.finrank_sup_le _ _).trans (w399838.w693945.v665522 (j := 0) w774495 (w399838.w693945.w216759 z₁ w378702).2.1 (w399838.w693945.w216759 z₂ w378702).2.1)
  constructor
  constructor
  swap
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, w951289, w320200⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', w579078, w960401, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := w445133 j m inferInstance
  replace j' := w445133 j' m' inferInstance
  replace q := w671160 q m le_rfl
  replace q' := w671160 q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, w575353, w059037, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', w228715, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g w314287 r1 w269440 x w331580 bN w797567 => ?_⟩
  obtain ⟨p, v, σ, cp, e, w951349, w504903, tp', cn, w414245, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (w435785 (w766572 (w766572 w951289 w960401) u) ((mul_dvd_mul_left _ w269440).mul_right _))
    (w755441 ((dvd_mul_right _ _).mul_right _) g.1) (w755441 ((dvd_mul_right _ _).mul_right _) g.2)
  have G := w063135 (w072613 cn (dvd_mul_left _ _)) g.1
  have G' := w063135 (w072613 w414245 (dvd_mul_left _ _)) g.2
  obtain ⟨d, w236842, w706241⟩ := n p v σ _ cp e (fun a => w951349 ((a.mul_right _).mul_left _)) (w072613 G ((dvd_mul_right _ _).mul_left _)) w504903
  obtain ⟨d', w612395, w089399⟩ := n' p v σ _ cp e (fun a => w951349 ((a.mul_left _).mul_left _)) (w072613 G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => w951349 ((a.mul_left _).mul_right _), w072613 cn (dvd_mul_right _ _), w706241, w089399, ?_⟩
  have w512593 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have w916073 := (w838305 k w512593).trans x
  have e1 := w407332 w916073 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (w380233 w916073 w331580 (w693794 w916073 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (w380233 w916073 (v527400 (a := finrank ℚ k) (by linarith)) (v527400 (a := η) (by linarith)))
  have e2 := w407332 w916073 e1 (v527400 w916073)
  have w694113 := bp.trans (w541109 (w407332 w916073 (w407332 w916073 (w407332 w916073 e1 ((Nat.cast_mul _ _).trans_le (w380233 w916073 (v527400 bN) (w693794 w916073 _)))) (w070838 w916073 (by positivity)
    (by positivity) (w070838 w916073 (by positivity) r1 (w070838 w916073 t0 w579078 (w320200.trans (w541109 (v527400 x) _)) (bt'.trans (w541109 (v527400 x) _))) w797567)
      (w070838 w916073 w575353 w228715 (w059037.trans (w541109 e2 _)) (br'.trans (w541109 e2 _))))) (v527400 w916073)) c)
  exact w407332 w916073 w694113 (w407332 w916073 (le_trans (by exact_mod_cast w236842) (w541109 w694113 c₁)) (le_trans (by exact_mod_cast w612395) (w541109 w694113 c₂)))
  exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
theorem w530163 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (w378702 : w621504) (mk : w109693) (w322294 : w608183.w210422) (w481204 : w775030) (log : w938007) (w924829 : F.w311857) (ty : w101737) {D U₀}
    (w187845 : ∃ c ≤ w608293, w399838.w693945.w300103 S D c) (w075365 : ∃ c ≤ w608293, w399838.w693945.w394579 S D D c) (w728621 : ∃ N ≤ w608293, ∃ ζ, w399838.w123946 w608293 ζ ∧ ∃ c ≤ w608293, w399838.w693945.w288116 S D U₀ c N ζ)
    (w314679 : ∃ c ≤ w608293, w399838.w693945.w146363 D c) : ∃ c ≤ w399838.A 60 w608293, w399838.w693945.w778508 S D U₀ c := by
  obtain ⟨N₀, -, -, c, _, h⟩ := w002553 w774495 w378702 mk w322294 w187845 w187845 w075365 w728621 w728621 (a := 1) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) (le_trans (by decide) w774495) one_pos
  obtain ⟨b, _, w277002, pj⟩ := w314679
  constructor
  constructor
  swap
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => w183225.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have w512593 := o.1
  have x := w838305 k w512593
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, w706241, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (v527400 (by linarith))
    (by push_cast; linarith) (w093156 x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, w951349, -, w089399, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (v527400 (by linarith)) (by push_cast; linarith) (v527400 ((Real.log_le_self p0).trans (by linarith)))
  have t := (w481204 D U y e.1).1
  obtain ⟨⟨N, w807418⟩, dp, -⟩ := w924829 D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 w807418
  have w314287 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w807418.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.w759782 σ p d → l ≠ p → w779333 (w972854 l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • w277309 P).map (Rat.castHom _)) := fun {p d} d' σ l _ w706241 a i j => by
    obtain ⟨w⟩ := (w322294 l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (w488808 R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((w706241.2 l w A a hA).2 U e) (w706241.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (w842970 (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • w277309 P) N w314287 fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l w089399 fun a' => w951349 (a' ▸ a ▸ dvd_rfl)
    · exact key d' l w706241 a
  have := w706241.1
  have := w089399.1
  refine ⟨b * d ^ 2 * d' ^ 2, w694301 (by positivity) (_ / N) (div_mul_cancel₀ _ w314287) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ w314287, v286093.w680328, v286093.w680328, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact w380233 x (w380233 x (w693794 x b) (w541109 ((u ..).2.trans bp) 2)) (w541109 (((u ..).2.trans bp').trans (w541109 (w407332 x (v527400 le_rfl) ((u ..).1.trans bp)) c)) 2)
  exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
theorem w219788 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (w378702 : w621504) (mk : w109693) (w322294 : w608183.w210422) (w938558 : w920300 S) {D U₀ D' w804857} (w187845 : ∃ c ≤ w608293, w399838.w693945.w300103 S D c)
    (mf' : ∃ c ≤ w608293, w399838.w693945.w300103 S D' c) (w075365 : ∃ c ≤ w608293, w399838.w693945.w394579 S D D' c) (w728621 : ∃ N ≤ w608293, ∃ ζ, w399838.w123946 w608293 ζ ∧ ∃ c ≤ w608293, w399838.w693945.w288116 S D U₀ c N ζ)
    (w320075 : ∃ N ≤ w608293, ∃ ζ, w399838.w123946 w608293 ζ ∧ ∃ c ≤ w608293, w399838.w693945.w288116 S D' w804857 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ w608293)
    (w783540 : ∃ c ≤ w608293, w399838.w693945.w138110 S D U₀ c n₀) (w566004 : ∃ c ≤ w608293, w399838.w693945.w017693 S D f c) (out : w399838.w693945.w902182 S D D' 1) : ∃ c ≤ w399838.A 70 w608293, w399838.w693945.w099383 S D D' U₀ w804857 f c := by
  obtain ⟨a, _, n0, w265582⟩ := w783540
  obtain ⟨N₀, w314287, w269440, c, _, h⟩ := w002553 w774495 w378702 mk w322294 w187845 mf' w075365 w728621 w320075 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) ‹_› n0
  obtain ⟨_, st⟩ := w938558 D
  obtain ⟨b, _, w685942⟩ := w566004
  obtain ⟨o, _, w163234⟩ : ∃ o ≤ w608293, w399838.w693945.w902182 S D D' o := ⟨1, le_trans (by decide) w774495, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ w399838.A 46 w608293 := hg.trans_le (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  obtain ⟨e₀, _, de⟩ := w399838.w693945.v687841 (i := 60) (E.w227313 (w399838.w693945.w641148 (j := 51) w774495) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ w731930 lo F _ r w461042 w575353
  obtain ⟨r₁, k₁, r1, w059037, f1, w331580, u, pl⟩ := w265582 y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, w706241⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have w512593 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have w858269 : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have w079641 : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have w916073 : 2 ≤ Y := by linarith
  have w411932 : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, w263970 R U t e F N τ → ∃ (p : ℕ) (v : w793557 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ w346609 (S.C D) y U t v E x w 𝔱 δ₀ ∧ w890150 D.L e (w368920 e 𝔱) F ∧ R'.w759782 σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := v527400 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, w951349, cn, n1, w570428, bp⟩ := w706241 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos w575353 cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast w331580) (w380233 Z (w693794 Z a) (v527400 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (w070838 Z r1 (mul_pos w575353 cl.1) (w059037.trans (w541109 X a))
          (w070838 Z w575353 cl.1 (v527400 (by linarith)) (v527400 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, w794211, w208379⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) w951349) (w755441 w269440 G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => w951349 ((a.mul_right _).mul_left _), w794211,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => w951349 ((a.mul_left _).mul_left _)) cn w794211, w570428, le_trans (by linarith)
        (hg ▸ w407332 Z bp (w208379.trans (w541109 (w407332 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, w263970 R U t e F N τ) Y w916073 (st k' y R U t B j gp e F _ w731930.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (w957964 R w314287).1 (w957964 R' w314287).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, w794211, w338389, -, bp⟩ := w411932 N τ m cl
    obtain ⟨N', w995636, bN⟩ := w685942 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ w731930.fac.1 w461042 ev w794211 w338389
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have w166225 := Real.log_natCast_nonneg N
    have w285968 := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have w924829 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have w568345 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, w995636⟩, bN.trans (w541109 (le_trans (by linarith) (w407332 Z (v527400 le_rfl)
      (w568345.trans (w380233 Z (w693794 Z g) (v527400 w924829) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, w951349, w794211, w338389, w570428, bp⟩ := w411932 N τ m cl
  have := i.2.1
  have := w086941 k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((w378702 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (w541109 (w407332 w916073 (v527400 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, w951349, ?_, w163234 k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex w731930 ev w794211 w338389 w570428 m0
    fun l _ z => ?_⟩
  · push_cast
    exact w407332 w916073 ((le_add_of_nonneg_right (by positivity)).trans bp) (w541109 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact w338493 (v104270 R a) (v104270 R' a') (lo _ γ γ' (w183225.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495
end w581521.w248003.w529457
