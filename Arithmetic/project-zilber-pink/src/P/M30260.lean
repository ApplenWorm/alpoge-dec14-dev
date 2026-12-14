import P.M43175
import P.M67296

set_option autoImplicit false
noncomputable section
namespace w581521.w441269
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : w719592 r} {s : Finset (w719592 r)} {col I : Finset (Fin r)}

theorem w355232 {π : ℤ} : #(w938593 s I π) = #{m ∈ s | Even (w875373 I m + π)} := by
  rw [card_filter, w938593, card_filter]
  exact sum_coe_sort s fun m => if Even (w875373 I m + π) then 1 else 0
section
variable {R : Type} [Ring R] {K K' S T Z : R} (i : K * K' = 1) (a : S * K = K' * S ∧ S * K' = K * S) (b : T * K = K' * T ∧ T * K' = K * T)
  (c : S * T = T * S)
include i a b c
theorem v715385 [IsDedekindFiniteMonoid R] (s : S * S = 1) (t : T * T = 1) (d : S * Z = -(Z * S))
    (e : T * (K' * Z * K) = -(K' * Z * K * T)) : K ^ 4 * Z = Z * K ^ 4 := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z * T = -(K' * K' * Z * K * K) := by
    linear_combination (norm := noncomm_ring) K' * e * T * K - K' * b.2 * Z * K * T * K - j * T * Z * K * T * K -
      T * Z * K * b.1 - T * Z * i * T - K' * K' * Z * K * t * K
  have g : S * (K' * K' * Z * K * K) = -(K * K * Z * K' * K' * S) := by
    linear_combination (norm := noncomm_ring) a.2 * K' * Z * K * K + K * a.2 * Z * K * K + K * K * d * K * K -
      K * K * Z * a.1 * K - K * K * Z * K' * a.1
  have h : K * K * Z * K' * K' = K' * K' * Z * K * K := by
    linear_combination (norm := noncomm_ring) g * S - S * f * S + c * Z * T * S + T * d * T * S - T * Z * c * S -
      T * Z * T * s - f - K * K * Z * K' * K' * s
  linear_combination (norm := noncomm_ring) K * K * h * K * K - K ^ 4 * Z * K' * j * K - K ^ 4 * Z * j +
    K * i * K' * Z * K ^ 4 + i * Z * K ^ 4
theorem w987737 [IsDedekindFiniteMonoid R] (d : S * Z = -Z) (e : T * (K' * Z) = K' * Z) : K ^ 4 * Z = Z := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z = K' * K' * Z := by linear_combination (norm := noncomm_ring) K' * e - K' * b.2 * Z - j * T * Z
  have h : K * K * Z = K' * K' * Z := by
    linear_combination (norm := noncomm_ring) S * f + a.2 * K' * Z + K * a.2 * Z + K * K * d - c * Z - T * d + f
  linear_combination (norm := noncomm_ring) K * K * h + K * i * K' * Z + i * Z
end

theorem v431237 {ι : Type} (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [prod_insert m, sum_insert m, ih, zpow_add₀ (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem w645499 : w825550 := by
  intro r A ϖ s col E η μ w hη w236842 I I' β π t
  classical
  have w512593 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : w719592 r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => w248530 A ϖ s col b - (c b : ℂ) • (w248530 A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [v431237, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.w645499 b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.w695273 (t.w645499 b m).1
  have w838305 : ∀ b ∈ β, w248530 A ϖ s col b * ((w248530 A ϖ s col b)ᵀ * w248530 A ϖ s col b) = w248530 A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, v424999, v608009 (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.w645499 b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have w862646 : ∀ b ∈ β, (w248530 A ϖ s col b)ᵀ * (w248530 A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • v201174 fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, w862646 b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, v424999, v424999, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.w645499 b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have w501625 : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (w838305 b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, w838305 b m, w862646 b m, d, ← mul_assoc (w248530 A ϖ s col b) (w248530 A ϖ s col b),
      ← mul_assoc (w248530 A ϖ s col b)ᵀ (w248530 A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have w281531 : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, w816339 A I u → w816339 A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (w248530 A ϖ s col u) (w248530 A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.w059037 a a' (by omega)).trans (by simp [e]))
    have e := (t.w645499 b m).2.2.2 b' m' n
    have a := (t.w645499 b m).1
    have a' := (t.w645499 b' m').1
    simp only [Y, w.w060009]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.v480196 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.v480196 a' (by simp [e])).sub_right (((k _ _ a.v480196 a'.v480196 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have w597002 : ∀ {M N : w892880 s}, w853093 E M → w853093 E N → w853093 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have w774227 : w853093 E (1 : w892880 s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨K, K', ⟨w450000, w456038⟩, w475049, w303567, w824431, w353047⟩ : ∃ K K' : w892880 s, (K * K' = 1 ∧ w853093 E K ∧ w853093 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → w536022 (v817012 A ϖ s col I₁) K K' ∧ w536022 (v817012 A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : w892880 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have w022064 := fun b m => (t.w645499 b m).1
    clear y2
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨by simp, w774227, w774227, by simp⟩, by simp [w536022], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 w838305 w862646 w501625 w022064 ⊢
      obtain ⟨G, G', ⟨w586492, g1, g2, w731638⟩, w969539, w120277, w393090, w002667⟩ := ih c0.2 w838305.2 w862646.2 w501625.2
        (fun a m a' m' => w281531 a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) w022064.2 x1.2
      have cg : Commute (Y b) G := (w120277 _).1 fun a m => w281531 b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u1, w780697⟩ := gen c0.1 w501625.1 w586492 cg
      have i := w558138 c0.1 w501625.1 u
      have w879939 : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have w087680 : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have w012955 : ∀ Y : w892880 s, w853093 E Y → w853093 E (w219224 (c b) u Y) := fun Y a p q => add_mem (w774227 p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) w087680) (add_mem (one_mem _) (mul_mem w879939 (pow_mem w087680 2)))) (add_mem (a p q) (mul_mem w087680 (w597002 a a p q))))
      have w393202 : w853093 E (Y b) := fun p q => sub_mem (w945789 E p q) (mul_mem w879939 (w945789 E q p))
      have c1 : Commute G (w219224 (c b) u (Y b)) := w942827 u cg.symm
      have c2 : G' * w219224 (c b) u (-Y b) = w219224 (c b) u (-Y b) * G' := w942827 u (by
        rw [← mul_one (G' * _), ← w586492, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 w586492, one_mul])
      refine ⟨G * w219224 (c b) u (Y b), w219224 (c b) u (-Y b) * G', ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, w586492], w597002 g1 (w012955 _ w393202),
        w597002 (w012955 _ fun p q => neg_mem (w393202 p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := w596053 (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) w512593
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (w512593 i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, w731638, ← mul_assoc,
          show (w219224 (c b) u (Y b))ᴴ = w219224 (c b) u (Y b)ᴴ by simp [w219224], ← w942827 (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, w745028, show (w248530 A ϖ s col b)ᵀᴴ = w248530 A ϖ s col b by rw [← w745028, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := w344839 c0.1 (w.v056009 _ (w598701 (w022064.1.mono l))) (w.v056009 _ (w.w764670 (w022064.1.mono l))) x1.1 w862646.1 w838305.1 u
        exact ⟨(w969539 I₁ l).1.mul a.1, a.2.mul (w969539 I₁ l).2⟩
      · rw [← mul_assoc, (w120277 T).1 a.2, mul_assoc, w942827 u a.1, mul_assoc]
      · rw [← mul_assoc, (w120277 T).2 a.2, mul_assoc, w942827 u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, w393090 Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (w942827 u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : w219224 (c b) u (Y b) * Z = Z := by simp [w219224, add_mul, mul_assoc, w780697 Z e]
        have := w002667 Z (by simpa only [c1.mul_pow, pow_succ (w219224 (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], w780697 Z e, this.2⟩
  have w805103 := mul_eq_one_comm.1 w450000
  have w420966 : ∀ i π, w514042 (w938593 s (I' i) π) * K = K' * w514042 (w938593 s (I' i) π) ∧ w514042 (w938593 s (I' i) π) * K' = K * w514042 (w938593 s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((w303567 _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← w450000, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, w450000, mul_one]
    · have a := (t.w645499 b m).2.2.1 i
      have a' : Odd (w875373 (I' i) (-b)) := by simpa [w875373] using a
      simp only [Y, w.w060009, mul_sub, mul_smul_comm, w598464, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, w514042 U * w514042 V = w514042 V * w514042 U := fun _ _ => w396367 _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun I₁ l => ⟨⟨w450000, w456038⟩, fun σ => ((w303567 _).1 fun b m => ?_).symm, fun X m => ⟨(w475049 I₁ l).1 X m, (w475049 I₁ l).2 X m⟩⟩,
    fun C h => (w303567 C).1 fun b m => h _ (sub_mem (w598701 (t.w645499 b m).1) (Submodule.smul_mem _ _ (w.w764670 (t.w645499 b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : w719592 r, b ⬝ᵥ μ σ = 0 → Commute (w248530 A ϖ s col b) (v201174 fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((w678752 _).trans (by rw [e, zero_smul]))
    have e := (t.w645499 b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.w060009]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := w824431 Z (v715385 w450000 (w420966 0 _) (w420966 1 _) (tt _ _) (w352645 _) (w352645 _) a0 a1)
    rw [mul_assoc K', (w303567 Z).1 fun b m => (e b m).symm, ← mul_assoc K', w805103, one_mul] at a1
    obtain ⟨r1, -, w080042⟩ := w921015 m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ w080042 r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (w983612 (smul_right_injective _ (sq b k) c1) n)
      have z := (t.w645499 b k).2.1 _ ⟨σ, rfl⟩
      have w915672 := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have w905775 := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.v728589, w080042.1, (t.w645499 b k).1.1] at w915672
      rw [w.v728589, w080042.1, (t.w645499 b k).1.v480196.1, mulVec_neg, dotProduct_neg] at w905775
      rw [w.w685942, ← w.v489123] at w915672 w905775 ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => w514042 (w938593 s (I' i) (π i)) * Z = -(Z * w514042 (w938593 s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [w514042, diagonal_mul, Matrix.neg_apply, mul_diagonal, w744000] at this
    rw [← sub_add_cancel q.1 p.1, w225935] at this
    simp only [add_assoc, Int.even_add (m := w875373 (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [w355232] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = w938593 s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = w938593 s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, w744000]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨w085608, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, w744000] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (w938593 s (I' 0) (π 0))ᶜ ∧ #W = #(w938593 s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← w355232, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (w938593 s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← w085608, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (v857391 _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [v424999, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have w085608 : ∀ p ∉ V 0, (v424999 (V 0) *ᵥ x) p = 0 := fun p h => by simp [v424999, mulVec_diagonal, h]
  generalize v424999 (V 0) *ᵥ x = x at a b n w085608
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, v424999, mulVec_diagonal, h] using congrFun a p
  obtain ⟨w586492, g1⟩ := w353047 (of fun p _ => x p) (w987737 w450000 (w420966 0 (π' 0)) (w420966 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, w514042, h, w085608]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, w514042, h, f1]))
  rw [← w586492, ← mul_assoc, w805103, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (w085608 p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, v201174, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

end w581521.w441269
