module
public import P.M03453
public import P.M94009
public import P.M49854
public import P.M04210
public import P.M36381
public import P.M02878
public import P.M69813
public import P.M67785
public import P.M63204
public import P.M22631
public import P.M44888
public import P.M50305
public import P.M48199

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w211720

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098

def w178546 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q₁' : ℕ} [NeZero q] [NeZero q₁] [NeZero q₁'] {w914655 : Φ × Fin (r + 1) → w189047} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e : ℝ} {Θ z w683295 US zc : ℝ},
    v037641 h η β r k₀ →
    ∀ s : v599355.w737879 w sc h η β r Φ q q₁ w914655 k₀ D R o ν lo U δ δ₁ S Λ e,
    w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc δ δ₁ o e Λ →
    Real.log q ≤ z → (q₁' : ℝ) * sc.T ^ c ≤ q₁ → zc ≤ Real.log q₁' →
    Real.log (∏ _x : w386538 Φ β r, (q : ℝ)) ≤ S →
    ∀ w858500 : ∀ x : w386538 Φ β r, w551197 w sc q₁' ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (w858500 x)) →
      Le w961946 (v640107 (β := β) s.y) (w889322.v361912 fun x => (w858500 x).tow889322)
        ((2 * δ₁ + C * w648824.v670591 sc 8 + C * (w021946 β r + 1) * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S)) *
          Real.sqrt (Fintype.card (w386538 Φ β r)))

variable {w : w883580.w178017}

private theorem w605805 {β : ℝ} {r : ℕ} (l : Fin (w021946 β r + 1)) : w398373 β r l ≤ 1 := by
  unfold w398373 w288658
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private theorem w239069 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q]
    [NeZero q] {ξ : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => Q)}
    {y : w889322 w (w502244.Box fun _ : Φ × Fin (r + 1) => q)} {δ : ℝ} (hδ : 0 ≤ δ) (h : Le w961946 ξ y δ) :
    Le w961946 (v640107 (β := β) ξ) (v640107 (β := β) y) (δ * Real.sqrt (w021946 β r + 1)) := by
  have hl : ∀ l : Fin (w021946 β r + 1), Le w961946 (ξ.smul (w398373 β r l)) (y.smul (w398373 β r l)) δ := by
    intro l
    refine v477383.w879698 (v477383.w196144 h _) ?_
    have h1 : ((w398373 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast w605805 l
    have h0 : (0 : ℝ) ≤ w398373 β r l := (w398373 β r l).2
    nlinarith
  have hc := v477383.w522502 (v477383.w854150 (v477383.w361091 hl)
    (v477383.w546029 (w379188 (Φ := Φ) (β := β) (r := r) q))) (w379188 (Φ := Φ) (β := β) (r := r) Q)
  refine v477383.w879698 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf

private theorem w490524 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ} [NeZero Q]
    (F : Φ × Fin (r + 1) → w889322 w (ZMod Q)) :
    w623087 (v640107 (β := β) (w889322.v361912 F)) (w889322.v361912 fun x : w386538 Φ β r => (F x.1).smul (w398373 β r x.2)) 0 := by
  classical
  intro X hX
  have w495200 : ∀ x : w386538 Φ β r, w369767 fun o => X o x := fun x =>
    w644756 (q := fun _ => Q) (X := fun x o => X o x) hX x
  have hind : w380137 fun (x : w386538 Φ β r) (o : w131897) => X o x := (w834876.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := w525773 hind
    (x := fun x : w386538 Φ β r => w398373 β r x.2 • (F x.1).Y fun o => X o x) fun x =>
      ⟨w518011 (((F x.1).smul (w398373 β r x.2)).mean _ (w495200 x)),
        ((F x.1).smul (w398373 β r x.2)).fix _ (w495200 x)⟩
  have heq : (v640107 (β := β) (w889322.v361912 F)).Y X =
      (w889322.v361912 fun x : w386538 Φ β r => (F x.1).smul (w398373 β r x.2)).Y X := by
    show w381257 Finset.univ (fun l => w398373 β r l • w381257 Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
      w381257 Finset.univ fun x : w386538 Φ β r => w398373 β r x.2 • (F x.1).Y fun o => X o x
    rw [w279415 hK _ hmem]
    simp only [w737853]
  rw [heq, dist_self]

private theorem w589528 {Γ : Type} [Fintype Γ] {y y' : w889322 w Γ} {e : ℝ} (h : w623087 y y' e) :
    w623087 y' y e := fun X hX => (dist_comm _ _).trans_le (h X hX)

private theorem w576797 (P : w189047) (c : ℝ≥0) (h η : ℝ) :
    w189047.w321324 (fun j k => c * P j k) h η = c • P.w321324 h η := by
  funext j μ
  simp only [w189047.w321324, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem w339632 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) :
    w189047.v364617 (fun j k => c * P j k) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k w713276 => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 k hab) (by positivity)
  · calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [h3 j k hj]
  · exact h4 j k fun h0 => w713276 (by simp [h0])

private theorem w717347 {c₀ : ℕ}
    (hcc : ∀ {w : w883580.w178017} {sc : w816080} {a b : ℕ → ℝ → ℝ≥0},
      (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.w514595 sc Q a)
      (_J' : w.w514595 sc Q b) {Q₂ : ℕ} [NeZero Q₂] (w210099 : w.w514595 sc Q₂ a) {ζ : w551197 w sc q a}
      {ζ' : w551197 w sc q' b}, w648824.w464626 ζ → w648824.w464626 ζ' →
      (q' : ℝ) * sc.T ^ c₀ ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → w648824.w841544 sc →
      Le (w648824.w549808 q q') ζ.tow889322 ζ'.tow889322 (w648824.v670591 sc 2))
    {sc : w816080} (hT : w648824.w841544 sc) {h η lo U zc : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    (hS : w502244.w332475 w sc h η m k₀ k₁ lo U zc) {P w497977 : w189047} (hP : P.v364617 m k₀ k₁) (hPb : w497977.v364617 m k₀ k₁)
    {c : ℝ≥0} (hc : c ≤ 1) (hle : ∀ j k, c * P j k ≤ w497977 j k)
    {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    (w904699 : zc ≤ Real.log q) (w908310 : Real.log q ≤ U) (hlo : lo ≤ Real.log Q) (w038899 : Q ≤ Q₂)
    (w006631 : Real.log Q₂ ≤ U) (hUT : U ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : (q' : ℝ) * sc.T ^ c₀ ≤ q) (w071167 : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (w821149 : w551197 w sc q (P.w321324 h η)) (w518035 : w648824.w464626 w821149)
    (w154145 : w551197 w sc q' (w497977.w321324 h η)) (w543378 : w648824.w464626 w154145) :
    Le (w648824.w549808 q q') (w821149.tow889322.smul c) w154145.tow889322 (5 * w648824.v670591 sc 2) := by
  have hPc : w189047.v364617 (fun j k => c * P j k) m k₀ k₁ := w339632 hP hc
  have w022361 : w189047.v364617 (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) m k₀ k₁ := w450190.w394659 hP hPc
  have w890153 : w189047.w321324 (fun j k => c * P j k) h η = c • P.w321324 h η := w576797 P c h η
  have w387345 : w189047.w321324 (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) h η =
      (1 / 2 : ℝ≥0) • (P.w321324 h η + c • P.w321324 h η) := by
    rw [w450190.w819292 P (fun j k => c * P j k), w890153]
  have w332728 : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hQQ' : (Q : ℝ) ≤ Q₂ := by exact_mod_cast w038899
  have w127002 : Real.log Q ≤ U := (Real.log_le_log w332728 hQQ').trans w006631
  have w778875 : lo ≤ Real.log Q₂ := hlo.trans (Real.log_le_log w332728 hQQ')
  obtain ⟨w173335⟩ := (hS P hP).1 Q hlo w127002
  obtain ⟨w961230⟩ := (hS w497977 hPb).1 Q hlo w127002
  have w580246 := (hS _ hPc).1 Q hlo w127002
  rw [w890153] at w580246
  obtain ⟨w066527⟩ := w580246
  have w328581 := (hS _ hPc).1 Q₂ w778875 w006631
  rw [w890153] at w328581
  obtain ⟨J₂⟩ := w328581
  have w812727 := (hS _ w022361).1 Q hlo w127002
  rw [w387345] at w812727
  obtain ⟨w473444⟩ := w812727
  have w436650 := (hS _ hPc).2 q w904699 w908310
  rw [w890153] at w436650
  obtain ⟨w445847, hca⟩ := w436650
  have w124710 := (hS _ w022361).2 q w904699 w908310
  rw [w387345] at w124710
  obtain ⟨w872185, hm⟩ := w124710
  have w869645 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := w127002.trans hUT
  have w435889 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := w006631.trans hUT
  have hn := w648824.w276882 c w071167 w869645 hT w173335 w066527 w473444 hm w518035 hca
  have hab : ∀ j μ, (c • P.w321324 h η) j μ ≤ w497977.w321324 h η j μ := by
    intro j μ
    simp only [w189047.w321324, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact hle _ _
    · simp
  have hl := hcc hab w066527 w961230 J₂ hca w543378 hq' w071167 hQ₂ w435889 w869645 hT
  refine v477383.w879698 (v477383.w257263 hl (w589528 hn)) ?_
  have w735590 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have he : 0 ≤ w648824.v670591 sc 2 := by unfold w648824.v670591; exact Real.rpow_nonneg w735590.le _
  have hc' : ((c : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

private theorem w171290 {τ τ' S : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (hS : 0 ≤ S) :
    w883580.w001460 τ S ≤ w883580.w001460 τ' S := by
  unfold w883580.w001460
  apply Real.sqrt_le_sqrt
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h2 := mul_le_mul_of_nonneg_right h hS
  linarith

private theorem w044754 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q] [NeZero q']
    (hE : ¬ Nonempty (w386538 Φ β r)) (ξ : w889322 w (w502244.Box fun _ : w386538 Φ β r => q))
    (y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q')) {δ : ℝ} (hδ : 0 ≤ δ) : Le w961946 ξ y δ := by
  have w759487 : ∀ (a : w502244.Box fun _ : w386538 Φ β r => q) (d : w502244.Box fun _ : w386538 Φ β r => q'),
      w961946 a d = a := fun a d => funext fun x => (hE ⟨x⟩).elim
  refine ⟨fun d => ?_, fun A X _ => ?_⟩
  · have hf : (fun a => w961946 a d) = id := funext fun a => w759487 a d
    rw [hf]; exact Function.bijective_id
  · have hf : (fun o => w961946 (A o) (X o)) = A := funext fun o => w759487 _ _
    rw [hf, dist_self]
    exact hδ

private theorem w932756 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => w961946 a d := by
  have hf : (fun a : (∀ α, ZMod (Q α)) => w961946 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) :=
    rfl
  rw [hf]; exact (Equiv.addRight _).bijective

private theorem w188763 {T lo : ℝ} (hT : 1 ≤ T) (q₁ : ℕ) [NeZero q₁] :
    ∃ Q Q₂ : ℕ, NeZero Q ∧ NeZero Q₂ ∧ Q ≤ Q₂ ∧ (q₁ : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      lo ≤ Real.log Q ∧ Real.log Q₂ ≤ Real.log q₁ + max 0 lo + 20 * Real.log T + 2 := by
  have w735590 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have w180663 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx₁ : 0 ≤ max 0 lo + 10 * Real.log T := add_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨N₁, hN₁, w941823, w981495⟩ := w450190.w533992 hx₁
  obtain ⟨N₂, hN₂, w583584, w648033⟩ := w450190.w533992 (x := 10 * Real.log T) (by positivity)
  have hq₁ : (1 : ℝ) ≤ q₁ := Nat.one_le_cast.2 (NeZero.pos q₁)
  have hN₁' : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.2 hN₁
  have hN₂' : (1 : ℝ) ≤ N₂ := Nat.one_le_cast.2 hN₂
  have w957931 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have w371426 : T ^ 10 ≤ (N₁ : ℝ) := by
    rw [← w957931]
    exact (Real.exp_le_exp.2 (by linarith [le_max_left 0 lo])).trans w941823
  have w463963 : T ^ 10 ≤ (N₂ : ℝ) := by rw [← w957931]; exact w583584
  have hl₁ : max 0 lo + 10 * Real.log T ≤ Real.log N₁ := by
    rw [← Real.log_exp (max 0 lo + 10 * Real.log T)]
    exact Real.log_le_log (Real.exp_pos _) w941823
  refine ⟨q₁ * N₁, q₁ * N₁ * N₂, ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩,
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q₁) (by omega)) (by omega)⟩,
    Nat.le_mul_of_pos_right _ (by omega), ?_, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left w371426 (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_left w463963 (by positivity)
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_nonneg hq₁
    linarith [le_max_right 0 lo]
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith

theorem w394808 : w178546 := by
  obtain ⟨c₀, hcc⟩ := w648824.w087084.w234383
  refine ⟨c₀ + 4, 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q₁' _ _ _ w914655 k₀ D R o ν lo U δ δ₁ S Λ e Θ z w683295 US zc hN s hR hqz w434895 w100591
    hS w858500 w375782
  have hT := hR.env.w350050
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w735590 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos w857782
  have w154330 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le w735590]
    have h3 := Real.exp_one_lt_d9
    have h5 : (3 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
    linarith
  have w441559 : 0 ≤ w648824.v670591 sc 2 := by unfold w648824.v670591; exact Real.rpow_nonneg w735590.le _
  have w291632 : w648824.v670591 sc 2 ≤ w648824.v670591 sc 8 := by
    unfold w648824.v670591
    exact Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have hS0 : 0 ≤ S := by
    refine le_trans (Real.log_nonneg ?_) hS
    rw [Finset.prod_const]
    exact one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q))
  have w532320 : 0 ≤ w883580.w001460 (sc.T ^ (-3 : ℝ)) S := by unfold w883580.w001460; exact Real.sqrt_nonneg _
  have hbase : 0 ≤ 2 * δ₁ + 10 * w648824.v670591 sc 8 +
      10 * (w021946 β r + 1) * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S) := by
    have := hR.w983140; have := hR.w270443; have := hR.w715459
    have : 0 ≤ w648824.v670591 sc 8 := by unfold w648824.v670591; exact Real.rpow_nonneg w735590.le _
    positivity
  by_cases hNe : Nonempty (w386538 Φ β r)
  swap
  · exact w044754 (w := w) (Φ := Φ) (β := β) (r := r) (q := q) (q' := q₁') hNe (v640107 (β := β) s.y)
      (w889322.v361912 fun x => (w858500 x).tow889322) (mul_nonneg hbase (Real.sqrt_nonneg _))
  have hM1 : (1 : ℝ) ≤ Fintype.card (w386538 Φ β r) := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Real.sqrt (Fintype.card (w386538 Φ β r)) := Real.one_le_sqrt.2 hM1
  have w684007 : (0 : ℝ) < q₁ := Nat.cast_pos.2 (NeZero.pos q₁)
  have w976105 : (0 : ℝ) < q₁' := Nat.cast_pos.2 (NeZero.pos q₁')
  have w236722 : (1 : ℝ) ≤ sc.T ^ (c₀ + 4) := one_le_pow₀ w857782
  have w371934 : (q₁' : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_right w976105.le w236722) w434895
  have w181936 : (q₁ : ℝ) ≤ q :=
    le_trans (le_mul_of_one_le_right w684007.le (one_le_pow₀ w857782)) s.w639505
  have w378185 : zc ≤ Real.log q₁ := w100591.trans (Real.log_le_log w976105 w371934)
  have w676072 : Real.log q₁ ≤ z := (Real.log_le_log w684007 w181936).trans hqz
  have w150177 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg w735590.le _
  have w208711 := hR.w883062; have w343628 := hR.w211571
  have w979508 : Real.log q₁ ≤ US := by linarith
  have hq₀ : (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by omega)) w976105.le) w434895
  obtain ⟨Q, Q₂, w307765, w201064, w038899, w071167, hQ₂, hlo, w287537⟩ := w188763 (lo := w683295) w857782 q₁
  have w006631 : Real.log Q₂ ≤ US := by
    have := max_le w150177 hR.w546014
    linarith
  have hcell : ∀ α : Φ × Fin (r + 1), ∃ ζ : w551197 w sc q₁ ((v599355.w929785 r η k₀ α.2).w321324 h η),
      w648824.w464626 ζ := fun α => (hR.w746093 _ (w597998.w872220 hN α.2)).2 q₁ w378185 w979508
  choose w890194 w637320 using hcell
  have h₁ := w239069 (β := β) (mul_nonneg hR.w983140 (Real.sqrt_nonneg _)) (s.upper w890194 w637320)
  have hx : ∀ x : w386538 Φ β r, Le (w648824.w549808 q₁ q₁') ((w890194 x.1).tow889322.smul (w398373 β r x.2))
      (w858500 x).tow889322 (5 * w648824.v670591 sc 2) := fun x =>
    w717347 hcc hT hR.w746093 (w597998.w872220 hN x.1.2) (w135500 hN x.1.2 (Nat.lt_succ_iff.1 x.2.2))
      (w605805 x.2) (fun j k => w534470 hN x.1.2 x.2 j k) w378185 w979508 hlo w038899 w006631 hR.w716809
      hq₀ w071167 hQ₂ (w890194 x.1) (w637320 x.1) (w858500 x) (w375782 x)
  have h₂ := v477383.w257263 (v477383.w361091 hx)
    (w589528 (w490524 (β := β) fun α => (w890194 α).tow889322))
  have w245098 := w787781 (β := β) hR.w715459 hR.w270443 s.mod
  have hτ := w423996 (σ := w386538 Φ β r) (Q := fun _ => q) (q := fun _ => q₁) (p := fun _ => q₁')
  have w551961 : (0 : ℝ) ≤ ∑ _x : w386538 Φ β r, (q₁' : ℝ) / q₁ := by positivity
  have hsum : ∑ _x : w386538 Φ β r, (q₁' : ℝ) / q₁ = Fintype.card (w386538 Φ β r) * ((q₁' : ℝ) / q₁) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have w502249 : (q₁' : ℝ) / q₁ ≤ (sc.T ^ (c₀ + 4))⁻¹ := by
    rw [div_le_iff₀ w684007, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact w434895
  have w990578 : (Fintype.card (w386538 Φ β r) : ℝ) ≤ sc.T := by
    refine hR.card_le.trans ?_
    calc sc.T ^ (1 / 100000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have w462571 : sc.T * sc.T ^ 3 ≤ sc.T ^ (c₀ + 4) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ w857782 (by omega)
  have w036682 : sc.T * (sc.T ^ (c₀ + 4))⁻¹ ≤ (sc.T ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact w462571
  have w828013 : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg w735590.le]
    norm_cast
  have w239805 : ∑ _x : w386538 Φ β r, (q₁' : ℝ) / q₁ ≤ sc.T ^ (-3 : ℝ) := by
    rw [hsum, w828013]
    refine le_trans ?_ w036682
    exact mul_le_mul w990578 w502249 (by positivity) w735590.le
  have hτ1 : ∑ _x : w386538 Φ β r, (q₁' : ℝ) / q₁ ≤ 1 :=
    w239805.trans (Real.rpow_le_one_of_one_le_of_nonpos w857782 (by norm_num))
  refine v477383.w879698 (v477383.w544287 (w647265 := w961946) h₁ h₂ (fun d => w932756 d) w551961 hτ1 ?_ w245098) ?_
  · convert hτ using 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have w117508 : (Fintype.card (w386538 Φ β r) : ℝ) =
        Fintype.card (Φ × Fin (r + 1)) * ((w021946 β r : ℝ) + 1) := by
      simp only [w386538, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have w405181 : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((w021946 β r : ℝ) + 1) =
        Real.sqrt (Fintype.card (w386538 Φ β r)) := by
      rw [w117508, Real.sqrt_mul (Nat.cast_nonneg _)]
    have w696009 : Real.sqrt (∑ _x : w386538 Φ β r, (5 * w648824.v670591 sc 2) ^ 2) =
        5 * w648824.v670591 sc 2 * Real.sqrt (Fintype.card (w386538 Φ β r)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity), mul_comm]
    have w528198 := w171290 w551961 w239805 hS0
    have w578897 : 0 ≤ w883580.w001460 (∑ _x : w386538 Φ β r, (q₁' : ℝ) / q₁) S := by
      unfold w883580.w001460; exact Real.sqrt_nonneg _
    rw [mul_assoc δ₁, w405181, w696009]
    set A := Real.sqrt (Fintype.card (w386538 Φ β r))
    set b : ℝ := (w021946 β r : ℝ) + 1
    have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (w021946 β r) : (0 : ℝ) ≤ w021946 β r)]
    have he := hR.w270443; have hΛ := hR.w715459
    have h1 : b * e ≤ 10 * b * e * A := by
      have hX : 0 ≤ b * e := by positivity
      calc b * e = (b * e) * 1 := by ring
        _ ≤ (b * e) * (10 * A) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * e * A := by ring
    have h2 : b * Λ * w883580.w001460 (∑ _x : w386538 Φ β r, (q₁' : ℝ) / q₁) S ≤
        10 * b * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S * A := by
      have w946843 : 0 ≤ b * Λ := by positivity
      have hX : 0 ≤ b * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S := by positivity
      calc b * Λ * w883580.w001460 (∑ _x : w386538 Φ β r, (q₁' : ℝ) / q₁) S
          ≤ b * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S := mul_le_mul_of_nonneg_left w528198 w946843
        _ = (b * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S) * 1 := by ring
        _ ≤ (b * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S) * (10 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S * A := by ring
    have h3 : 5 * w648824.v670591 sc 2 * A ≤ 5 * w648824.v670591 sc 8 * A := by
      have := mul_le_mul_of_nonneg_right w291632 (by positivity : (0 : ℝ) ≤ 5 * A)
      linarith
    have hfin : (2 * δ₁ + 10 * w648824.v670591 sc 8 + 10 * b * (e + Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S)) * A =
        2 * (δ₁ * A) + 2 * (5 * w648824.v670591 sc 8 * A) + 10 * b * e * A +
          10 * b * Λ * w883580.w001460 (sc.T ^ (-3 : ℝ)) S * A := by ring
    rw [hfin]
    linarith

end w920300.v468098.w211720
