import P.M40319
import P.M33189
import P.M66880
import P.M23374
import P.M00954
import P.M52004

namespace w595962

open w242173.K w123946 Height Module

def w311484 (g k N d : ℕ) : ℕ := 2 * d * (N ^ (2 * g)) ^ d + w100696 g (2 * k * (d * N ^ 2)) + g

def w931695 (e : ℕ → ℕ) (N d n : ℕ) : ℕ := (w987445 e n (w695650 n * d + 1) + n * n) * (d * N ^ 2)

def w660672 (g d n c s : ℕ) : ℕ := d * ((w695650 n * d + 1) * (c + (g + 1) * (3 * d * w119604 d)) +
  w695650 n * ((4 ^ g + 1) * d + d * w119604 d + 1) + s) + ((4 ^ g + 1) * d + d * w119604 d)

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem w544855.w948751.v900834 (w290733 : w313156.w299671 e C) (w464261 : w545929 g N c) (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : w544855 g k ⊤} (sep : X.w948751 r) (r₀ : r ≠ 0) (hd : d = w933826 g k N)
    (hn : n = w311484 g k N d) (hr : (w931695 e N d n).factorial ∣ r) : X.v144756.encard ≤ ((2 * 3 ^ w660672 g d n c
      (∑ m ∈ Finset.range (w987445 e n (w695650 n * d + 1)), C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.w014242 N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := w356216 L
  have hF : w119604 (finrank ℚ L) ≤ w119604 d := by
    unfold w119604
    gcongr
  choose a ha using fun m : X.v144756 => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : v760179 i (p b hb) (v779970 N X.Ω ((N : ℝ) • v382633 b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.w800783 · (v382633 b))).symm.trans h.2⟩
  have ne (b : w811617 (Fin g)) (hb : (b : w811617 (Fin g) ⧸ X.lattice) ∈ X.v144756) (s) : ∃ l, D.form s l (v382633 b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', w568087, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (w971493 X.w499241 even N₀ ((N : ℝ) • v382633 b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero w568087 fun z => hl (by simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : w811617 (Fin g)) : w811617 (Fin g) ⧸ X.lattice) ∈ X.v144756 := fun σ => map_zero _
  have hy : v760179 i (p 0 zero) (w071700 N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [w791820 X.w499241, show v382633 (0 : w811617 (Fin g)) = 0 by ext <;> simp [v382633]]
    simp [v159054, w071700, sym, w561525.w287139]
  choose J w513829 using ne 0 zero
  have hE := D.w844408 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => w513829 s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.w806976 δ
  have mem (m : X.v144756) : (a m : w811617 (Fin g) ⧸ X.lattice) ∈ X.v144756 := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) → w529675 (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, w002451, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, w311484, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) : logHeight (w250290 δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * w119604 d : ℕ) := by
    have h₁ := frame.w047000 (p b hb)
    have h₂ := w117552 X.w499241 N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := w663529.w876982 b
      obtain ⟨l, hl⟩ := w663529.w495393.1 hm
      exact_mod_cast w561525.w949402 (a := v382633 b) ⟨m, l, m₀, .trans (by ext <;> simp [v382633]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg) (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := w493333 w290733 (n := n) (r := w695650 n * d + 1) (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => w789767 (D.trace δ) x) (w544855.w031822 theta hE E₀ hS)
    (fun j Q hQ z x => w993661 (fun l => (theta l).1) hQ
      (w544855.w040853 theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.w331688 frame N₀ even x.2)
    (fun f => (w544855.w095477 theta (by positivity) f).imp fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, w311484]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold w100696
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : w811617 (Fin g) // (b : w811617 (Fin g) ⧸ X.lattice) ∈ X.v144756} => ⟨v382633 b, ne b b.2⟩)
    (fun b => D.w730684 δ (hp b b.2))
    (fun j hj Q hQ z x => sep.w712243 r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * w119604 d) : ℕ)) (by positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.w908750 frame N₀ even w464261 hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (w632496 (X.w029741 (mul_ne_zero X.ne_zero N₀))
    (x := fun m => w250290 δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz => ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.w730684 δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.w331688 frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [w660672, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.w730684 δ (hp _ (mem m))
    obtain ⟨κ', w568087, hκ'⟩ := D.w730684 δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.w378275 frame (ne _ (mem m)) (z := κ * z / κ') (a' := v382633 (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := w019166 X.w499241 N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (w663529.w495393.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [v382633, mul_sub]

private theorem v983619 (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum).sum,
    fun hf => w823596.w686899.w980339 (w823596.w686899.map (by fun_prop) (w823596.w686899.w980339 (w823596.w686899.map (by fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (w312143 (fun k => f (g, k)) (by omega)).trans (w312143
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

attribute [local irreducible] Computable in
theorem w629100 (w464261 : w950587) : w778614 := by
  intro e C w290733
  obtain ⟨c, hc, w464261⟩ := w464261
  obtain ⟨N, hN, w240417⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * w493923 x.1 :=
    ⟨_, by unfold w493923; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, w644468⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = w933826 x.1 x.2 (N x) :=
    ⟨_, by unfold w933826; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = w311484 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold w311484 w100696; fun_prop, fun _ => rfl⟩
  obtain ⟨r, hr, le⟩ := v983619 fun x => w931695 e (N x) (d x) (n x)
  obtain ⟨B, hB, le'⟩ := v983619 fun x => (2 * 3 ^ w660672 x.1 (d x) (n x) (c x.1 (N x))
    (∑ m ∈ Finset.range (w987445 e (n x) (w695650 (n x) * d x + 1)), C m 1) + 1) ^ n x * (x.2 * N x * x.2) ^ (2 * x.1)
  refine ⟨fun t => 2 * (r t).factorial, B, fun he hC => ?_, fun t => ⟨by positivity, even_two_mul _,
    fun g k X ht sep => ?_⟩⟩
  · obtain ⟨s, hs, w410163⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = w695650 (n x) :=
      ⟨_, by unfold w695650; fun_prop, fun _ => rfl⟩
    obtain ⟨b, hb, w779527⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = w987445 e (n x) (s x * d x + 1) :=
      ⟨_, (w974679.w931091 he).comp (by fun_prop), fun _ => rfl⟩
    obtain ⟨u, hu, w012213⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ Finset.range (b x), C m 1 :=
      ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
        w823596.w686899.w980339 (w823596.w686899.map (w823596.w686899.v377363 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
    obtain ⟨w, hw, w784294⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = c x.1 (N x) := ⟨_, hc.comp .fst hN, fun _ => rfl⟩
    have := hr (by simp only [w931695, ← w410163, ← w779527]; fun_prop)
    exact ⟨by fun_prop, hB (by simp only [w660672, w119604, ← w410163, ← w779527, ← w012213, ← w784294]; fun_prop)⟩
  · have w376869 : 8 ∣ N (g, k) := w240417 _ ▸ Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _) 2
    exact (sep.v900834 w290733 (w464261 g _ (w240417 (g, k)).ge ((by norm_num : 4 ∣ 8).trans w376869))
      (by rw [w240417, w493923]; positivity) w376869 (by positivity) (w644468 (g, k)) (en (g, k))
      ((Nat.factorial_dvd_factorial (le t g k ht)).mul_left 2)).trans (Nat.cast_le.2 (le' t g k ht))

end w595962
