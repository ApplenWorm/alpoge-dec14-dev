import P.M10298
import P.M05556
set_option autoImplicit false
open Set Module Matrix
open Fintype (card)
namespace w249175.P.w258768

theorem w504903 {Z J : Type} [Fintype J] (f : J → Z → Q) (A B : Set Z) (hA : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ A, g a = 0) → g = 0)
    (hB : ∀ g ∈ Submodule.span Q (range f), (∀ a ∈ B, g a = 0) → g = 0) (p : J → Q) : (∀ z ∈ A, ∑ j, p j * f j z = 0) ↔ ∀ z ∈ B, ∑ j, p j * f j z = 0 := by
  have m : (fun z => ∑ j, p j * f j z) ∈ Submodule.span Q (range f) := (Submodule.mem_span_range_iff_exists_fun Q).2 ⟨p, funext fun z => by simp⟩
  exact ⟨fun h z _ => congrFun (hA _ m h) z, fun h z _ => congrFun (hB _ m h) z⟩

theorem w501914 (hk : w678707) {ι : Type} [Fintype ι] {k : w036667} {u v : ι → Q} (u0 : u ≠ 0) (v0 : v ≠ 0) (hu : w878349 k u) (w573381 : w878349 k v) {c : Q} (c0 : c ≠ 0) {a b r : ℕ}
    (j : Fin r → (Fin a → ι) × (Fin b → ι)) : w878349 k (fun l => c * w401430 (v454453 a u) (v454453 b v) (j l)) ∧ ht (fun l => c * w401430 (v454453 a u) (v454453 b v) (j l)) ≤ a * ht u + b * ht v := by
  constructor
  · obtain ⟨y, w674330, d, d0, rfl⟩ := hu
    obtain ⟨y', w399631, d', w761428, rfl⟩ := w573381
    refine ⟨fun l => w401430 (v454453 a y) (v454453 b y') (j l), fun l => mul_mem (prod_mem fun s _ => w674330 _) (prod_mem fun s _ => w399631 _), c * d ^ a * d' ^ b,
      mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ d0)) (pow_ne_zero _ w761428), funext fun l => ?_⟩
    simp only [w401430, v454453, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  · have nz : ∀ (e : ℕ) (w : ι → Q), w ≠ 0 → v454453 e w ≠ 0 := fun e w h h0 => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_ne_zero_iff.2 (fun _ _ => hi) (congrFun h0 fun _ => i)
    have h1 := (hk _ ι (fun l => c * w401430 (v454453 a u) (v454453 b v) (j l)) u).2.1 (fun l => w401430 (v454453 a u) (v454453 b v) (j l)) ⟨c, c0, rfl⟩
    have h2 := (hk _ _ (w401430 (v454453 a u) (v454453 b v)) fun l => w401430 (v454453 a u) (v454453 b v) (j l)).2.2.2.2.2.1 fun l => Or.inr ⟨j l, 1, IsOfFinOrder.one, (one_mul _).symm⟩
    rw [(hk _ _ (v454453 a u) (v454453 b v)).2.2.2.1 (nz _ _ u0) (nz _ _ v0), (hk _ ι u u).2.2.2.2.1, (hk _ ι v v).2.2.2.2.1] at h2
    exact h1.trans_le h2

theorem den (w626871 : w183713) (w553143 : w470326) {ι T : Type} [Fintype ι] [AddCommGroup T] {x : T → ι → Q} {L : w403676 ι} (w246440 : v176951 x L) {S : Set T}
    (dense : ∀ b, b ∈ v510590 x (AddSubgroup.closure S)) (e : ℕ) : ∃ W ⊆ w689164 S ((2 * e + 1) ^ card ι), W.Finite ∧ ∀ g ∈ w523590 e x, (∀ a ∈ W, g a = 0) → g = 0 := by
  have d : ∀ g ∈ w523590 e x, (∀ a ∈ w689164 S ((2 * e + 1) ^ card ι), g a = 0) → g = 0 := fun g hg h => by
    obtain ⟨p, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Q).1 hg
    have e1 : ∀ a, p ⬝ᵥ v454453 e (x a) = (∑ w, p w • fun z => ∏ s, x z (w s)) a := fun a => by simp [dotProduct, v454453]
    have e2 : ∀ a, (fun J => p J.1) ⬝ᵥ w401430 (v454453 e (x a)) (v454453 0 (x a)) = p ⬝ᵥ v454453 e (x a) := fun a => by simp [dotProduct, Fintype.sum_prod_type, w401430, v454453]
    have := w626871 ι ι T x x L L e 0 (fun J => p J.1) S w246440 w246440 fun a ha => by
      rw [e2, e1]
      exact h a (by simpa using ha)
    exact funext fun b => (e1 b).symm.trans (dense b e p fun a ha => (e2 a).symm.trans (this a ha))
  obtain ⟨r, j, z, _, -, m, d0, -, s⟩ := w553143 T _ _ _ univ (w504903 _ _ univ d fun g _ h => funext fun a => h a trivial)
  refine ⟨range z, range_subset_iff.2 fun i => (m i).1, finite_range z, fun g hg h => funext fun w => ?_⟩
  obtain ⟨c, hc⟩ := s g hg
  have : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero d0 (funext fun i => by
    have := (hc (z i) (Or.inr trivial)).symm.trans (h _ ⟨i, rfl⟩)
    simpa [mulVec, dotProduct, mul_comm] using this)
  simpa [this] using hc w (Or.inr trivial)
end w249175.P.w258768
open w249175 w249175.P.w258768

theorem w249175.P.w224877 (w661475 : w573538) (hk : w678707) (ql : v675595) (mod : v824674) (w309444 : w741569) (w626871 : w183713) (w884758 : w214240) (w170027 : w275434) (w553143 : w470326) (w708351 : w371328) (w336717 : w818606) (w236595 : w025537) : w249175.w951194 := by
  intro ι T D _ _ _ k R β x ξ τ M Z S t U ⟨t0, w383021, hS, hU⟩ w512847 dense
  obtain ⟨L, G, eq, w012489, -⟩ := mod ι T D k R β x ξ τ M
  have w686523 := ql T _ (w309444 ι T D k R β x ξ τ M L G eq).1.2
  obtain ⟨c₀, w292559, ex⟩ := eq.exact
  have w246440 : v176951 x (c₀ • L) := M.ext _ ex
  have w824653 : ∀ i, w231743 k ((c₀ • L) i) := fun i j => mul_mem w292559 (eq.w824653 i j)
  generalize c₀ • L = L' at w246440 w824653
  have w172888 : w379601 x (w731930 2 R) := w170027 ι T D k R β x ξ τ M
  have c1 := w661475.2.1 2 R
  have w915672 := (w661475.2.2.1 2 R _ le_rfl).trans (w661475.1 (2 + 1) 4 R R (by omega) le_rfl)
  generalize w731930 2 R = C at w172888 c1 w915672
  generalize w731930 4 R = w790561 at w915672 ⊢
  have w905775 := (v715385 (by omega)).trans w915672
  clear w915672
  have fd := M.fd
  have le := M.le
  have f1 : (1 : ℝ) ≤ finrank ℚ k := by exact_mod_cast (finrank_pos : 0 < finrank ℚ k)
  have w749787 : 2 ≤ Z := by exact_mod_cast (show (2 : ℝ) ≤ Z by linarith)
  have w517678 : finrank ℚ k ≤ Z := by exact_mod_cast (show (finrank ℚ k : ℝ) ≤ Z by linarith)
  by_contra h
  obtain ⟨ν, J, A, hA, w513829, hN, hK⟩ := v952775 R C Z (by omega) c1 w749787
  have w229224 : card ι ≤ R := by omega
  obtain ⟨w928543, w466517⟩ := w708351 ι T x univ (C * 4 ^ ν) (A * 4 ^ ν) 1 J w246440.ne ⟨0, trivial⟩
  obtain ⟨i, hi, hr⟩ := w466517 one_pos ((Nat.pow_le_pow_right (Nat.succ_pos _) w229224).trans_lt hN)
  obtain ⟨c, c0, hc⟩ := w172888 ν ((i + 1) * A) (C * 4 ^ ν) le_rfl
  rw [show (i + 1) * A * 4 ^ ν + C * 4 ^ ν = C * 4 ^ ν + i * (A * 4 ^ ν) + A * 4 ^ ν by ring] at hc
  have s0 : 0 < 4 ^ ν := by positivity
  have w309507 : (i + 1) * A ≤ 4 ^ ν := (Nat.mul_le_mul_right A (by omega)).trans w513829
  generalize 4 ^ ν = s at w513829 hN hK hr hc s0 w309507
  have w525168 : C * s + i * (A * s) + A * s ≤ C * s + J * 1 * (A * s) := by
    have := Nat.mul_le_mul_right (A * s) (show i + 1 ≤ J * 1 from hi)
    rw [add_mul, one_mul] at this
    omega
  generalize C * s + i * (A * s) = k' at hr hc w525168
  obtain ⟨K0, hK0⟩ : ∃ K0, 1 + K0 = k' + A * s := ⟨k' + A * s - 1, by have := Nat.mul_pos (show 0 < A by omega) s0; omega⟩
  obtain ⟨W, w247127, w187560, w850106⟩ := den w626871 w553143 w246440 dense (1 + 65 * (k' + A * s))
  have n1 : (2 ^ ν * (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι) ^ 2 ≤ Z ^ w790561 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) w229224)) 2).trans ((hK _ w525168).trans (Nat.pow_le_pow_right (by omega) w905775))
  have n0 : 1 ≤ 2 ^ ν := Nat.one_le_two_pow
  generalize (2 * (1 + 65 * (k' + A * s)) + 1) ^ card ι = w387423 at w247127 n1
  generalize 2 ^ ν = n at hc n1 n0
  have w570428 : ((n : ℝ) * w387423) ^ 2 * t ≤ 1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast n1) t0).trans (not_le.1 h).le
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : AddSubgroup T, ∀ a, a ∈ Γ ↔ w878349 k (x a) :=
    ⟨{ carrier := {a | w878349 k (x a)}
       add_mem' := fun a b => ((w884758 ι T x L' w246440).2 k w824653 _ _ a b).1
       zero_mem' := w012489
       neg_mem' := fun a => by
         have := ((w884758 ι T x L' w246440).2 k w824653 _ _ w012489 a).2
         rwa [zero_sub] at this }, fun _ => Iff.rfl⟩
  have good : ∀ a ∈ W, ∀ n' ≤ n, w878349 k (x (n' • a)) ∧ ht (x (n' • a)) ≤ 2 * Z := fun a ha n' hn => by
    have w087246 := w686523.2.2 S w387423 t t0 (fun b hb => (hS b hb).2) a (w247127 ha)
    have w105579 := w686523.1 n' a
    rw [natCast_zsmul, Int.cast_natCast] at w105579
    obtain ⟨l, -, hl, rfl⟩ := w247127 ha
    refine ⟨(hΓ _).1 (Γ.nsmul_mem (Γ.list_sum_mem fun b hb => (hl b hb).elim (fun m => (hΓ _).2 (hS b m).1) fun m => neg_mem_iff.1 ((hΓ _).2 (hS _ m).1)) _), ?_⟩
    have w358612 : (n' : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have w862949 := (mul_le_mul_of_nonneg_left w087246 (sq_nonneg (n' : ℝ))).trans (mul_le_mul_of_nonneg_right w358612 (by positivity))
    rw [← mul_assoc, ← mul_pow] at w862949
    linarith [hU (n' • l.sum)]
  have w293545 : v441415 x := v202846 M.w455305.w403806
  obtain ⟨i0, w674330, ne⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < card ι by omega)
  have w010263 : (fun z => x z i0) ≠ 0 := by simpa using w263977 x M.w455305.lin ne.symm 0
  have w568561 : ∀ d : Q, (fun z => x z w674330 - d * x z i0) ∈ w523590 1 x := fun d => by
    have := (w523590 1 x).sub_mem (w306582 w674330) ((w523590 1 x).smul_mem d (w306582 i0))
    exact this
  obtain ⟨φ, v, w573381⟩ := w604243
  have w857491 := fun d : Q => w252397 w293545 (w568561 d) (w306582 i0) K0
  rw [hK0] at w857491
  obtain ⟨p, -, ρ, w873201, w129223, w889255⟩ := w739387 {a ∈ W | x a i0 ≠ 0} (w187560.subset fun a m => m.1) (fun a => φ (x a w674330 / x a i0))
    (fun Y => ∃ g ∈ w523590 (k' + A * s) x, g ≠ 0 ∧ ∀ a ∈ Y, g a = 0) (fun Y Y' sub m => m.imp fun g q => ⟨q.1, q.2.1, fun a ha => q.2.2 a (sub ha)⟩)
    ⟨_, (w857491 0).1, (w857491 0).2 (w263977 x M.w455305.lin ne 0) w010263, fun a ha => ha.elim⟩
    (fun p _ => ⟨_, (w857491 (x p w674330 / x p i0)).1, (w857491 _).2 (w263977 x M.w455305.lin ne _) w010263, fun a ha => mul_eq_zero_of_left (by
      rw [← φ.injective ha.2]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ ha.1.2).symm) _⟩) fun Y hY sub => by
    choose g g1 g2 w731638 using hY
    have q := w755863 w293545 (w306582 i0) Finset.univ g g1
    rw [show (Finset.univ : Finset (Option (Fin 8 × Fin 8))).card = 65 by simp] at q
    refine q.2 w010263 g2 (w850106 _ q.1 fun a ha => ?_)
    by_cases h0 : x a i0 = 0
    · exact mul_eq_zero_of_left h0 _
    obtain ⟨o, ho⟩ := mem_iUnion.1 (sub ⟨ha, h0⟩)
    rw [Pi.mul_apply, Finset.prod_apply]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ o) (w731638 o a ho))
  replace w129223 := fun g m q => by_contra fun q' => w129223 ⟨g, m, q', q⟩
  replace w889255 := fun g m q => by_contra fun q' => w889255 ⟨g, m, q', q⟩
  obtain ⟨r, j, z, z', w485201, w646542, d1, d2, sp⟩ := w553143 T _ _ _ _ (w504903 (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) _ _ (fun g m => w129223 g (hc.le m)) fun g m => w889255 g (hc.le m))
  obtain ⟨S', T', inj, hst⟩ := v512875 w293545 (k := k') (m := A * s) (fun l z => c z * row x n ((i + 1) * A) (C * s) z (j l)) _ (w568561 (x p w674330 / x p i0)) (w306582 i0) w010263 (fun g m => sp g (hc.ge m))
    fun g m q => w889255 g m fun a ha => q a (Or.inr ha)
  have ev : ∀ a, x a i0 ≠ 0 → v (((x a w674330 - x p w674330 / x p i0 * x a i0) / x a i0) ^ (A * s)) = ‖φ (x a w674330 / x a i0) - φ (x p w674330 / x p i0)‖ ^ (A * s) := fun a ha => by
    rw [map_pow, w573381, sub_div, mul_div_cancel_right₀ _ ha, map_sub]
  have lo : ∀ q, (2 * ρ) ^ (A * s) ≤ v (((x (z q) w674330 - x p w674330 / x p i0 * x (z q) i0) / x (z q) i0) ^ (A * s)) := fun q => by
    rw [ev _ (w646542 q).1.1.2]
    exact pow_le_pow_left₀ (by positivity) (w646542 q).1.2 _
  have up : ∀ q, v (((x (z' q) w674330 - x p w674330 / x p i0 * x (z' q) i0) / x (z' q) i0) ^ (A * s)) ≤ ρ ^ (A * s) := fun q => by
    rw [ev _ (w646542 q).2.1.2]
    exact pow_le_pow_left₀ (norm_nonneg _) (w646542 q).2.2 _
  have E := w336717 v r _ _ _ S' T' _ _ (((2 * ρ) ^ (A * s)) ^ finrank Q (w523590 k' x)) ((ρ ^ (A * s)) ^ finrank Q (w523590 k' x)) d1 d2 inj
    (fun q => v.pos_iff.1 (lt_of_lt_of_le (by positivity) (lo q))) (hst z fun q => ⟨Or.inl (w646542 q).1, (w646542 q).1.1.2⟩) (hst z' fun q => ⟨Or.inr (w646542 q).2, (w646542 q).2.1.2⟩)
    (by positivity) fun I hI => by
      have := w938532 I _ _ (by positivity) lo (fun q => v.nonneg _) up
      rwa [hI] at this
  have w942729 : ∀ y : Fin r → T, (∀ q, y q ∈ W) → (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)).det ≠ 0 →
      w673381 v (of fun q l => c (y q) * row x n ((i + 1) * A) (C * s) (y q) (j l)) ≤ Z * (r * ((s + C * s) * (2 * Z)) + r * Real.log r) := fun y hy d => by
    have g1 := fun q => good _ (hy q) n le_rfl
    have g2 := fun q => good _ (hy q) 1 n0
    simp only [one_smul] at g2
    have w731638 := fun q => w501914 hk (w246440.ne _) (w246440.ne _) (g1 q).1 (g2 q).1 (c0 (y q)) j
    refine ((w236595 k r Z _ fd w517678 d fun q => (w731638 q).1).2 φ v w573381).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (Nat.cast_nonneg _))
    refine (Finset.sum_le_card_nsmul _ _ (((s : ℝ) + C * s) * (2 * Z)) fun q _ => (w731638 q).2.trans ?_).trans_eq (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have a1 : (((i + 1) * A : ℕ) : ℝ) ≤ s := by exact_mod_cast w309507
    rw [add_mul (s : ℝ), Nat.cast_mul C]
    exact add_le_add ((mul_le_mul_of_nonneg_left (g1 q).2 (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right a1 (by positivity)))
      (mul_le_mul_of_nonneg_left (g2 q).2 (by positivity))
  have r1 : r ≤ v857391 (k' + A * s) x univ := by
    have a := v163401 (fun J z => c z * row x n ((i + 1) * A) (C * s) z J) (Subtype.val : {w ∈ {a ∈ W | x a i0 ≠ 0} | ‖φ (x w w674330 / x w i0) - φ (x p w674330 / x p i0)‖ ≤ ρ} → T)
    rw [hc] at a
    exact (w485201.trans_le a).trans (v163401 (fun w (z : (univ : Set T)) => v454453 (k' + A * s) (x z) w) fun z : T => ⟨z, trivial⟩)
  have r2 : v857391 k' x univ ≤ finrank Q (w523590 k' x) := by
    have a := v163401 (fun w z => v454453 k' (x z) w) (Subtype.val : ↥(univ : Set T) → T)
    exact a
  have w080042 := (w928543 k').1
  refine fin w873201 (w080042.trans_le r2) (by omega) ((r1.trans ((w928543 _).2.2.trans ((Nat.pow_le_pow_right (Nat.succ_pos _) w229224).trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ w525168) R)))).trans_lt hN) w513829 s0 w749787 hA le_rfl (w942729 z (fun q => (w646542 q).1.1.1) d1) (w942729 z' (fun q => (w646542 q).2.1.1) d2) ?_ E
  unfold wt
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl
