import P.M34427

set_option autoImplicit false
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
section
section
variable {k k' : w870640} {r r' : ℕ}
theorem w766572 (a : w581013 r (w239167 k)) (b : w581013 r' (w239167 k')) : w581013 (r * r') (w239167 (k ⊔ k')) := fun q O σ p n v i =>
  w183225.2 (sup_le (a := k) (b := k') (c := (RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ)).toIntermediateField (map_ratCast σ))
    (w183225.1 (w435785 a (dvd_mul_right _ _) q O σ p n v i)) (w183225.1 (w435785 b (dvd_mul_left _ _) q O σ p n v i)))
theorem w072613 {D : w063846} {C : D.v410370} {y} {R : w878481 C k y} {σ τ} (h : R.w915899 r σ τ) (d : r' ∣ r) : R.w915899 r' σ τ := w873735.2 (w755441 d (w873735.1 h))
theorem w838305 (k : w870640) {η : ℝ} (h : 0 ≤ η) : 2 ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by positivity)
end
variable {S : w911996} (w187845 : w415104 S) (w378702 : w621504)
include w187845 w378702
theorem v929462 (D : w063846) {ζ : ℂ} (a : IsAlgebraic ℚ ζ) : ∃ c : ℕ, ∀ {y k η}, (S.C D).w231743 k y → (S.C D).v489348 k y η →
    ∃ (k₀ : w870640) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).w231743 k₀ y ∧ (S.C D).v489348 k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ w581013 r (w239167 k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, h⟩ := w187845 D
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  obtain ⟨r, w575353, u⟩ := w088592 w378702 ℚ⟮ζ⟯
  refine ⟨c + r + 1, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    w445133 i' le_sup_left inferInstance, w671160 o' le_sup_left le_rfl, mul_pos d0 w575353, w766572 (w378702 k₀).2 u,
    w070838 (w838305 k o.1) d0 w575353 (by rwa [Nat.cast_natAbs, Int.cast_abs]) (w093156 (w838305 k o.1) r)⟩
variable (mk : w109693) (w322294 : w608183.w210422)
include mk w322294
theorem v002914 (w075365 : w210422 S) (w728621 : w022171 S) {D U₀ D' w804857} (s : Top.w488272 D U₀) (s' : Top.w488272 D' w804857) (a : ℕ) {n₀ : ℕ} (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c : ℕ, ∀ y ∈ w398963 U₀, ∀ y' ∈ w398963 w804857, ∀ k η (k₁ : w870640) (r₁ : ℕ), (S.C D).w231743 k y → (S.C D).v489348 k y η →
    (S.C D').w231743 k y' → (S.C D').v489348 k y' η → FiniteDimensional ℚ k₁ → w581013 r₁ (w239167 k₁) →
    ∃ (k' : w870640) (R : w878481 (S.C D) k' y) (R' : w878481 (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).w231743 k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : w793557 p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, w293723.w686899 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.w915899 N σ τ ∧
        R.w759782 σ p d ∧ R'.w759782 σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨c₁, N₁, ζ, n1, az, h₁⟩ := w728621 D U₀ s
  obtain ⟨c₂, N₂, ζ', w570428, w078050, h₂⟩ := w728621 D' w804857 s'
  obtain ⟨b₁, g₁⟩ := v929462 w187845 w378702 D az
  obtain ⟨b₂, g₂⟩ := v929462 w187845 w378702 D' w078050
  obtain ⟨c, h⟩ := w075365 D D' (w909258 s) (w909258 s')
  obtain ⟨w⟩ := (w322294 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional w078050.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  constructor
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
theorem v385814 (w314679 : w191386) (w481204 : w775030) (log : w938007) (w924829 : F.w311857) : w350914 S := fun ty w075365 w728621 D U₀ s => by
  obtain ⟨N₀, -, -, c, h⟩ := v002914 w187845 w378702 mk w322294 w075365 w728621 s s 1 one_pos
  obtain ⟨b, w277002, pj⟩ := w314679 D
  constructor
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
end
open w608183.w977758 (w056814 w506142 w837870) in
theorem w338493 {n n' l : ℕ} [Fact l.Prime] {g : w427199 n ℚ_[l]} {g' : w427199 n' ℚ_[l]} {u u' U β} (h : w056814 g u) (h' : w056814 g' u')
    (k : w234091.w693517 u u' U β β) : ∀ a ∈ U, g' *ᵥ w827376 (β *ᵥ a) = w693447 β *ᵥ g *ᵥ w827376 a := fun a m => by
  obtain ⟨d, A, B, d0, a1, a2, e⟩ := k
  have q : ∀ {A : Matrix _ _ ℤ}, A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • β → w608183.w622489 ℚ_[l] A = (d : ℚ_[l]) • w693447 β := fun e =>
    Matrix.ext fun i j => by simpa [w608183.w622489, w693447] using congrArg (Rat.cast : ℚ → ℚ_[l]) (congrFun₂ e i j)
  have : (g' * w608183.w622489 ℚ_[l] A) *ᵥ w827376 a = (w608183.w622489 ℚ_[l] B * g) *ᵥ w827376 a := w837870 (P := (mulVecLin _).eqLocus (mulVecLin _)) (fun a m => funext fun i =>
    ((h'.mul (w506142 A)).v821038 a i).eq (((w506142 B).mul h).v821038 a i) fun N p => by simpa [sub_mulVec] using e N p a m i)
      (Submodule.subset_span ⟨a, m, rfl⟩)
  rw [q a1, q a2, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact (congrArg (g' *ᵥ ·) (w608183.w123324.v337269 (Rat.castHom ℚ_[l]) β a)).trans
    (smul_right_injective _ (Nat.cast_ne_zero (R := ℚ_[l]).2 d0.ne') this)
theorem w620783 {S : w911996} (w187845 : w415104 S) (w378702 : w621504) (mk : w109693) (w322294 : w608183.w210422) (w398810 : w370804) : w422882 S := by
  intro w075365 w728621 w783540 w938558 w566004 out f D U₀ D' w804857 s cr s'
  obtain ⟨a, n₀, n0, w265582⟩ := w783540 D U₀ s cr
  obtain ⟨N₀, w314287, w269440, c, h⟩ := v002914 w187845 w378702 mk w322294 w075365 w728621 s s' (1 * a + (1 + 1 + 1) + 1) n0
  obtain ⟨_, st⟩ := w938558 D
  obtain ⟨b, w685942⟩ := w566004 f D
  obtain ⟨o, w163234⟩ := out D' D
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  obtain ⟨e₀, de⟩ := w398810 ((1 + (g + 1) + 1) * b)
  constructor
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
end w581521.w248003.w529457
